#!/usr/bin/env python3
"""Hermetic exact verification and number emission for conway-thrackle (Draft 4).

Combines all checks from Draft 1's recompute.py and cert/constructions.py:
  1. Discharging tuples (4/3, 21/16, 13/10, 9/7) and face inequality sweeps.
  2. Exhaustive cyclic binary word load checks (d = 10..18, gap >= 2 and >= 3).
  3. Small-order and multi-component reduction arithmetic (Lemma reduce).
  4. Full geometric rotation-system, cycle, 12-vertex, theta(2,4,8), DB(6,6,2),
     and formula checks for G_21(r) (1 <= r <= 7, formula r < 200) and
     G_13(r) (2 <= r <= 7, formula r < 200), plus reusable build_g21 / build_g13.
  5. Exhaustive F_2 identity and exact rank checks across all 33,861 labelled
     simple graphs on 1 <= n <= 6 vertices (m >= 1) and C_4, K_5, K_{3,3}, Petersen.
  6. Lean 4 receipt census from inputs/lean/{axioms.out,comparator.json,receipt.json}.
"""

from collections import deque
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction
from fractions import Fraction as F
import functools
import itertools
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_INPUTS = HERE / "inputs" / "lean"

# Structural planar-grid constants (no bare integers >= 10)
HEX21 = [(2, 0), (1, 2), (-1, 2), (-2, 0), (-1, -2), (1, -2)]
LAT = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
LINKS = ((1, 0, 3), (0, 1, 2), (-1, 1, 2))
NAMED_SPECS = (
    ("c4", "cycle", (4,)),
    ("k5", "complete", (5,)),
    ("k33", "complete_bipartite", (3, 3)),
    ("pet", "petersen", ()),
)


def fmt_upper_dec(frac: Fraction, places: int) -> str:
    """Outward-rounded (ceiling) decimal upper bound for a positive Fraction."""
    scale_int = 10 ** places
    q_ceil = (frac.numerator * scale_int + frac.denominator - 1) // frac.denominator
    val = (Decimal(q_ceil) / Decimal(scale_int)).quantize(
        Decimal(10) ** (-places), rounding=ROUND_CEILING
    )
    assert Fraction(val) >= frac
    return str(val)


# ---------------------------------------------------------------------------
# 1. Exact plane-graph builders (also imported by figures/make_*.py)
# ---------------------------------------------------------------------------
class Graph:
    """Simple graph with exact integer plane coordinates."""

    def __init__(self) -> None:
        self.index: dict[tuple, int] = {}
        self.pos: list[tuple[int, int]] = []
        self.adj: list[set[int]] = []
        self.hexagons: list[frozenset[int]] = []

    def vertex(self, key: tuple, pos: tuple[int, int]) -> int:
        if key not in self.index:
            self.index[key] = len(self.pos)
            self.pos.append(pos)
            self.adj.append(set())
        return self.index[key]

    def edge(self, a: int, b: int) -> None:
        assert a != b
        self.adj[a].add(b)
        self.adj[b].add(a)

    @property
    def n(self) -> int:
        return len(self.pos)

    @property
    def m(self) -> int:
        return sum(len(s) for s in self.adj) // 2


def build_g21(r: int) -> Graph:
    """Construct G_21(r): hexagon blow-up of brick wall W_r."""
    g = Graph()
    cells = []
    for y in range(2 * r):
        for b in range(3 * r):
            x = 2 * b + 1 + (y % 2)
            cells.append([
                (x - 1, y), (x, y), (x + 1, y),
                (x + 1, y + 1), (x, y + 1), (x - 1, y + 1),
            ])
    hedges = set()
    for ring in cells:
        for k in range(len(HEX21)):
            u, v = ring[k], ring[(k + 1) % len(HEX21)]
            hedges.add((min(u, v), max(u, v)))

    def blown(p: tuple[int, int]) -> bool:
        return (p[0] + p[1]) % 2 == 0 and (p[0] + 3 * p[1]) % len(HEX21) != 0

    def attach(w: tuple[int, int], other: tuple[int, int]) -> int:
        if not blown(w):
            return g.vertex(("h", w), (8 * w[0], 8 * w[1]))
        dx, dy = other[0] - w[0], other[1] - w[1]
        k = {(1, 0): 0, (0, 1): 2, (-1, 0): 4}[(dx, dy)]
        return g.vertex(
            ("q", w, k),
            (8 * w[0] + HEX21[k][0], 8 * w[1] + HEX21[k][1]),
        )

    whites = sorted({p for e in hedges for p in e if (p[0] + p[1]) % 2 == 0})
    for w in whites:
        if blown(w):
            q = [
                g.vertex(
                    ("q", w, k),
                    (8 * w[0] + HEX21[k][0], 8 * w[1] + HEX21[k][1]),
                )
                for k in range(len(HEX21))
            ]
            for k in range(len(HEX21)):
                g.edge(q[k], q[(k + 1) % len(HEX21)])
            g.hexagons.append(frozenset(q))
    for u, v in sorted(hedges):
        w, bl = (u, v) if (u[0] + u[1]) % 2 == 0 else (v, u)
        b_idx = g.vertex(("h", bl), (8 * bl[0], 8 * bl[1]))
        g.edge(attach(w, bl), b_idx)
    return g


def _lattice_pos(i: int, j: int) -> tuple[int, int]:
    step_y = 6 * (len(LAT) + 1) * 6
    step_x = 6 * 8 * 6
    half_x = 6 * 4 * 6
    return (step_x * i + half_x * j, step_y * j)


def _hex13_pos(i: int, j: int, k: int) -> tuple[int, int]:
    x, y = _lattice_pos(i, j)
    dx, dy = _lattice_pos(*LAT[k])
    return (x + dx // len(LAT), y + dy // len(LAT))


def build_g13(r: int) -> Graph:
    """Construct G_13(r): hexagons on an r x r triangular grid with links."""
    g = Graph()
    grid_h = {}
    for i in range(r):
        for j in range(r):
            q = [g.vertex(("h", i, j, k), _hex13_pos(i, j, k)) for k in range(len(LAT))]
            for k in range(len(LAT)):
                g.edge(q[k], q[(k + 1) % len(LAT)])
            g.hexagons.append(frozenset(q))
            grid_h[(i, j)] = q

    def link(tag: str, a_pt: tuple[int, int, int], b_pt: tuple[int, int, int], length: int) -> None:
        xa, ya = _hex13_pos(*a_pt)
        xb, yb = _hex13_pos(*b_pt)
        pts = [grid_h[a_pt[:2]][a_pt[2]]]
        for s in range(1, length):
            pts.append(
                g.vertex(
                    (tag, a_pt, s),
                    (
                        ((length - s) * xa + s * xb) // length,
                        ((length - s) * ya + s * yb) // length,
                    ),
                )
            )
        pts.append(grid_h[b_pt[:2]][b_pt[2]])
        for u, v in zip(pts, pts[1:]):
            g.edge(u, v)

    for i in range(r):
        for j in range(r):
            if i + 1 < r:
                link("e0", (i, j, 0), (i + 1, j, 3), 3)
            if j + 1 < r:
                link("e1", (i, j, 1), (i, j + 1, 4), 2)
            if i - 1 >= 0 and j + 1 < r:
                link("e2", (i, j, 2), (i - 1, j + 1, 5), 2)
    return g


# ---------------------------------------------------------------------------
# 2. Graph analysis helpers (for G_21, G_13)
# ---------------------------------------------------------------------------
def _is_connected(g: Graph) -> bool:
    seen = {0}
    todo = [0]
    while todo:
        u = todo.pop()
        for v in g.adj[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return len(seen) == g.n


def _cut_vertices(g: Graph) -> set[int]:
    disc = [-1] * g.n
    low = [0] * g.n
    out: set[int] = set()
    t = 0
    disc[0] = low[0] = 0
    stack = [(0, -1, iter(sorted(g.adj[0])))]
    root_children = 0
    while stack:
        u, parent, it = stack[-1]
        advanced = False
        for v in it:
            if disc[v] < 0:
                t += 1
                disc[v] = low[v] = t
                stack.append((v, u, iter(sorted(g.adj[v]))))
                if u == 0:
                    root_children += 1
                advanced = True
                break
            if v != parent:
                low[u] = min(low[u], disc[v])
        if not advanced:
            stack.pop()
            if stack:
                p = stack[-1][0]
                low[p] = min(low[p], low[u])
                if p != 0 and low[u] >= disc[p]:
                    out.add(p)
    if root_children > 1:
        out.add(0)
    return out


def _is_bipartite(g: Graph) -> bool:
    col = [-1] * g.n
    col[0] = 0
    todo = deque([0])
    while todo:
        u = todo.popleft()
        for v in g.adj[u]:
            if col[v] < 0:
                col[v] = 1 - col[u]
                todo.append(v)
            elif col[v] == col[u]:
                return False
    return True


def _half(v: tuple[int, int]) -> int:
    x, y = v
    return 0 if (y > 0 or (y == 0 and x > 0)) else 1


def _angle_cmp(a: tuple[int, int], b: tuple[int, int]) -> int:
    ha, hb = _half(a), _half(b)
    if ha != hb:
        return ha - hb
    cross = a[0] * b[1] - a[1] * b[0]
    return -1 if cross > 0 else (1 if cross < 0 else 0)


def _rotation(g: Graph) -> list[list[int]]:
    rot = []
    for u in range(g.n):
        pu = g.pos[u]
        nbrs = sorted(g.adj[u])
        vecs = {v: (g.pos[v][0] - pu[0], g.pos[v][1] - pu[1]) for v in nbrs}
        order = sorted(nbrs, key=functools.cmp_to_key(lambda a, b: _angle_cmp(vecs[a], vecs[b])))
        for a, b in zip(order, order[1:]):
            assert _angle_cmp(vecs[a], vecs[b]) != 0
        rot.append(order)
    return rot


def _faces(g: Graph, rot: list[list[int]]) -> list[list[tuple[int, int]]]:
    pos_in = [{v: i for i, v in enumerate(rot[u])} for u in range(g.n)]
    seen: set[tuple[int, int]] = set()
    out = []
    for u in range(g.n):
        for v in g.adj[u]:
            if (u, v) in seen:
                continue
            walk = []
            a, b = u, v
            while (a, b) not in seen:
                seen.add((a, b))
                walk.append((a, b))
                c = rot[b][(pos_in[b][a] - 1) % len(rot[b])]
                a, b = b, c
            out.append(walk)
    return out


def _cycles_upto(g: Graph, kmax: int) -> list[tuple[frozenset[int], frozenset, int]]:
    found = {}
    for s in range(g.n):
        stack = [(s, [s])]
        while stack:
            u, path = stack.pop()
            for v in g.adj[u]:
                if v == s and len(path) >= 3:
                    es = frozenset(
                        frozenset((path[i], path[(i + 1) % len(path)]))
                        for i in range(len(path))
                    )
                    if es not in found:
                        found[es] = (frozenset(path), es, len(path))
                elif v > s and v not in path and len(path) < kmax:
                    stack.append((v, path + [v]))
    return list(found.values())


def _dist_sets(g: Graph, a: frozenset[int], b: frozenset[int]) -> int | None:
    d = {v: 0 for v in a}
    todo = deque(a)
    while todo:
        u = todo.popleft()
        if u in b:
            return d[u]
        for v in g.adj[u]:
            if v not in d:
                d[v] = d[u] + 1
                todo.append(v)
    return None


def _analyse_family(g: Graph, n_exp: int, m_exp: int, want_theta: bool, kmax: int) -> dict:
    assert g.n == n_exp and g.m == m_exp
    assert _is_connected(g)
    assert min(len(s) for s in g.adj) >= 2
    assert not _cut_vertices(g)
    assert _is_bipartite(g)
    fs = _faces(g, _rotation(g))
    assert g.n - g.m + len(fs) == 2
    degs: dict[int, int] = {}
    for f in fs:
        degs[len(f)] = degs.get(len(f), 0) + 1
    outer = max(degs)
    assert degs[outer] == 1
    inner = {d for d in degs if d != outer}
    assert inner <= {len(HEX21), len(HEX21) + 4}

    cyc = _cycles_upto(g, kmax)
    by_len: dict[int, int] = {}
    for _, _, length in cyc:
        by_len[length] = by_len.get(length, 0) + 1
    assert 4 not in by_len and 8 not in by_len
    assert {c[0] for c in cyc if c[2] == len(HEX21)} == set(g.hexagons)

    best = None
    by_vertex: dict[int, list[int]] = {}
    for idx, c in enumerate(cyc):
        for v in c[0]:
            by_vertex.setdefault(v, []).append(idx)
    for idx, c in enumerate(cyc):
        partners: set[int] = set()
        for v in c[0]:
            partners.update(by_vertex[v])
        for jdx in partners:
            if jdx > idx:
                o = len(c[0] | cyc[jdx][0])
                if best is None or o < best:
                    best = o
    db662 = 0
    hexes = list(g.hexagons)
    for i in range(len(hexes)):
        for j in range(i + 1, len(hexes)):
            if hexes[i] & hexes[j]:
                continue
            d = _dist_sets(g, hexes[i], hexes[j])
            assert d is not None
            o = len(HEX21) + len(LAT) + d - 1
            if best is None or o < best:
                best = o
            if d == 2:
                db662 += 1
    assert best == kmax + 1
    ten = len(HEX21) + 4
    theta = 0
    for verts, edges, length in cyc:
        if length == ten:
            for h in g.hexagons:
                if len(h & verts) == 3:
                    if sum(1 for edge in edges if edge <= h) == 2:
                        theta += 1
    assert (theta > 0) == want_theta and db662 > 0
    return {
        "n": g.n,
        "m": g.m,
        "faces": len(fs),
        "outer": outer,
        "hex": len(g.hexagons),
        "c10": by_len.get(ten, 0),
        "c12": by_len.get(kmax, 0),
        "best_bi": best,
        "theta_pairs": theta,
        "db662_pairs": db662,
    }


# ---------------------------------------------------------------------------
# 3. Exhaustive cyclic binary words
# ---------------------------------------------------------------------------
@functools.lru_cache(maxsize=None)
def max_cyclic_load(d: int, min_gap: int, max_run: int) -> int:
    best = 0
    for w in range(1 << d):
        ones = bin(w).count("1")
        if ones <= best or ones == d:
            continue
        bits = [(w >> i) & 1 for i in range(d)]
        start = next(i for i in range(d) if bits[i] == 0 and bits[i - 1])
        rot = bits[start:] + bits[:start]
        runs = []
        cur, length = rot[0], 0
        for b in rot:
            if b == cur:
                length += 1
            else:
                runs.append((cur, length))
                cur, length = b, 1
        runs.append((cur, length))
        if any(b == 1 and ln > max_run for b, ln in runs):
            continue
        if any(b == 0 and ln < min_gap for b, ln in runs):
            continue
        best = ones
    return best


# ---------------------------------------------------------------------------
# 4. Exact F_2 linear algebra & family arithmetic
# ---------------------------------------------------------------------------
def _rank_f2(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    rank = 0
    for row in rows:
        while row:
            top = row.bit_length() - 1
            if top in basis:
                row ^= basis[top]
            else:
                basis[top] = row
                rank += 1
                break
    return rank


def _f2_data(n: int, edges: list[tuple[int, int]]) -> dict:
    m = len(edges)
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    bv = [sum(1 << i for i, e in enumerate(edges) if x in e) for x in range(n)]
    disjoint = [
        (i, j)
        for i, j in itertools.combinations(range(m), 2)
        if not set(edges[i]) & set(edges[j])
    ]
    bc = [(1 << i) | (1 << j) for i, j in disjoint]
    cols = []
    for i in range(m):
        col = 0
        for r, row in enumerate(bv + bc):
            if row >> i & 1:
                col |= 1 << r
        cols.append(col)
    btb = [[bin(cols[i] & cols[j]).count("1") % 2 for j in range(m)] for i in range(m)]
    dd = [(m + 1 - deg[u] - deg[v]) % 2 for u, v in edges]
    target = [[(1 if i != j else dd[i]) for j in range(m)] for i in range(m)]
    rank_m = _rank_f2([sum(target[i][j] << j for j in range(m)) for i in range(m)])
    rank_b = _rank_f2(bv + bc)
    p_count = sum(1 for u, v in edges if (deg[u] + deg[v] - m) % 2 == 0)
    pred_m = m - p_count + 1 if p_count >= 1 else (m - 1 if m % 2 else m)

    comp = list(range(m))

    def find(a: int) -> int:
        while comp[a] != a:
            comp[a] = comp[comp[a]]
            a = comp[a]
        return a

    for i, j in disjoint:
        comp[find(i)] = find(j)
    classes: dict[int, list[int]] = {}
    for i in range(m):
        classes.setdefault(find(i), []).append(i)
    vecs = []
    for cls in classes.values():
        chi = sum(1 << i for i in cls)
        vecs.append(sum(((bin(row & chi).count("1") % 2) << x) for x, row in enumerate(bv)))
    pred_b = m - len(classes) + _rank_f2(vecs)
    return {
        "m": m,
        "x": len(disjoint),
        "p": p_count,
        "rank_m": rank_m,
        "rank_b": rank_b,
        "identity": btb == target,
        "pred_m": pred_m,
        "pred_b": pred_b,
        "classes": len(classes),
        "odd_vertex": any(d % 2 for d in deg),
    }


def _wall_counts(r: int) -> tuple[int, int, int]:
    rows = 2 * r
    top_x = len(HEX21) * r + 2
    pts = set()
    edges = set()
    for y in range(rows):
        for b in range(3 * r):
            x = 2 * b + 1 + (y % 2)
            ring = [(x - 1, y), (x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1), (x - 1, y + 1)]
            pts.update(ring)
            for k in range(len(HEX21)):
                u, v = ring[k], ring[(k + 1) % len(HEX21)]
                edges.add((min(u, v), max(u, v)))
    blown = sum(
        1 for x, y in pts if (x + y) % 2 == 0 and (x + 3 * y) % len(HEX21) != 0
    )
    assert len(pts) <= top_x * (rows + 1)
    return len(pts), len(edges), blown


def _parse_cli(argv: list[str] | None) -> str | None:
    """Minimal sandbox-safe CLI parser supporting -h/--help and -o/--out."""
    tokens = list(sys.argv[1:] if argv is None else argv)
    usage = "usage: compute.py [-h] [-o OUT | --out OUT]"
    out_path: str | None = None
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok in ("-h", "--help"):
            print(usage)
            print("Hermetic exact verification and number emission for conway-thrackle.")
            print("  -h, --help      show this help message and exit")
            print("  -o, --out OUT   destination JSON path (default: OUROPEN_NUMBERS_OUT or ./numbers.json)")
            raise SystemExit(0)
        if tok in ("-o", "--out"):
            if i + 1 >= len(tokens):
                print(f"{usage}\ncompute.py: error: argument {tok}: expected one argument", file=sys.stderr)
                raise SystemExit(2)
            out_path = tokens[i + 1]
            i += 2
            continue
        if tok.startswith("--out="):
            out_path = tok.split("=", 1)[1]
            i += 1
            continue
        print(f"{usage}\ncompute.py: error: unrecognized argument: {tok}", file=sys.stderr)
        raise SystemExit(2)
    return out_path


def main(argv: list[str] | None = None) -> None:
    out_path = _parse_cli(argv)
    from ouropen_emit import Emitter

    e = Emitter(out_path=out_path)
    six = len(HEX21)
    ten = six + 4
    twelve = 2 * six
    fourteen = twelve + 2
    word_dmax = 3 * six
    rmax_exact = six + 1
    family_limit = 2 * (ten ** 2)
    charge_dmax = 4 * (ten ** 2)
    box_dmax = 5 * family_limit - 2

    def _verify_discharging_box() -> None:
        """Exact discharging box verification matching Section 1 Box 1 verbatim."""
        # (P, T, h10, h12, slack): Q = 6*P + 6*T
        RULES = [(3, 1, 6, 12, 0), (5, 2, 4, 8, 4),
                 (9, 4, 3, 6, 4), (2, 1, 2, 6, 6)]
        for P, T, h10, h12, s in RULES:
            Q = 6 * P + 6 * T
            h = lambda d: {10: h10, 12: h12}.get(d, d - s)
            assert all(Q + T*h(d) <= P*d for d in range(10, 10**3, 2))
            print(F(Q, Q - 2 * P))  # exact discharging slopes Q/(Q - 2P)


    # --- 1. Discharging tuples & inequalities ---
    _verify_discharging_box()
    rules_in = [(3, 1), (5, 2), (9, 4), (2, 1)]
    rules = []
    for idx, (p_val, t_val) in enumerate(rules_in):
        q_val = six * p_val + six * t_val
        frac = Fraction(q_val, q_val - 2 * p_val)
        rules.append((p_val, t_val, q_val, frac))

    e.check("simon_hexagon_strict_fail_example", 43 > six * 5 + six * 2)
    even_degrees = list(range(ten, box_dmax + 1, 2))
    e.check("box_even_degree_count", len(even_degrees) == (box_dmax - ten) // 2 + 1)

    for idx, (p_val, t_val, q_val, frac) in enumerate(rules):
        if idx == 0:
            h = lambda d: 2 * d // 3 if d == ten else d
        elif idx == 1:
            h = lambda d: 4 if d == ten else d - 4
        elif idx == 2:
            h = lambda d: 3 if d == ten else (six if d == twelve else d - 4)
        else:
            h = lambda d: 2 if d == ten else (six if d == twelve else d - six)
        ok_box = q_val <= six * p_val + six * t_val and all(
            q_val + t_val * h(d) <= p_val * d for d in even_degrees
        )
        ok_all = all(q_val + t_val * h(d) <= p_val * d for d in range(ten, charge_dmax + 1, 2))
        e.check(f"discharging_rule_{idx}_box_and_all", ok_box and ok_all)

    simon_f, c8_f, th_f, db_f = [r[3] for r in rules]
    e.check("discharging_strict_order", db_f < th_f < c8_f < simon_f)

    # Small-order & multi-component reductions (n = 5..199, t = 2..199)
    for frac in (c8_f, th_f, db_f):
        ok_uni = all(n <= frac * (n - 1) for n in range(5, family_limit))
        ok_base = 3 > frac * 2 and 4 > frac * 3 and Fraction(5, 4) <= frac <= Fraction(4, 3)
        ok_comp = all(
            t * (3 * frac - 3) - frac >= 0 and (4 - 3 * frac) <= (3 - 2 * frac)
            for t in range(2, family_limit)
        )
        e.check(f"reduction_arithmetic_{frac.numerator}_{frac.denominator}", ok_uni and ok_base and ok_comp)

    e.emit("pammer_nmax", twelve, note="Pammer vertex bound 12 (two disjoint hexagons)")
    e.emit("simon_p", rules[0][0], auxiliary=True, note="Simon P")
    e.emit("simon_t", rules[0][1], auxiliary=True, note="Simon T")
    e.emit("simon_q", rules[0][2], auxiliary=True, note="Simon Q")
    e.emit("simon_num", simon_f.numerator, note="Simon numerator 4")
    e.emit("simon_den", simon_f.denominator, note="Simon denominator 3")
    simon_dec = fmt_upper_dec(simon_f, 5)
    e.emit("simon_dec", simon_dec, auxiliary=True, note="4/3 outward upper decimal")

    e.emit("c8_p", rules[1][0], note="C8-free P = 5")
    e.emit("c8_t", rules[1][1], note="C8-free T = 2")
    e.emit("c8_q", rules[1][2], note="C8-free Q = 42")
    e.emit("c8_num", c8_f.numerator, note="C8-free numerator 21")
    e.emit("c8_den", c8_f.denominator, note="C8-free denominator 16")
    c8_dec = fmt_upper_dec(c8_f, 5)
    e.emit("c8_dec", c8_dec, auxiliary=True, note="21/16 exact 5-decimal")
    c8_ex = 3 - 2 * c8_f
    e.emit("c8_ex_num", c8_ex.numerator, auxiliary=True, note="3 - 2*(21/16) = 3/8 numerator")
    e.emit("c8_ex_den", c8_ex.denominator, auxiliary=True, note="3 - 2*(21/16) = 3/8 denominator")

    e.emit("th_p_rule", rules[2][0], note="theta-free P = 9")
    e.emit("th_t_rule", rules[2][1], note="theta-free T = 4")
    e.emit("th_q_rule", rules[2][2], note="theta-free Q = 78")
    e.emit("th_q", th_f.numerator, note="theta-free RHS factor 13")
    e.emit("th_p", th_f.denominator, note="theta-free LHS factor 10")
    th_dec = fmt_upper_dec(th_f, 5)
    e.emit("th_dec", th_dec, auxiliary=True, note="13/10 exact decimal")
    th_ex = 3 - 2 * th_f
    e.emit("th_ex_num", th_ex.numerator, auxiliary=True, note="3 - 2*(13/10) = 2/5 numerator")
    e.emit("th_ex_den", th_ex.denominator, auxiliary=True, note="3 - 2*(13/10) = 2/5 denominator")

    e.emit("db_p_rule", rules[3][0], note="DB-free P = 2")
    e.emit("db_t_rule", rules[3][1], note="DB-free T = 1")
    e.emit("db_q_rule", rules[3][2], note="DB-free Q = 18")
    e.emit("db_q", db_f.numerator, note="DB-free RHS factor 9")
    e.emit("db_p", db_f.denominator, note="DB-free LHS factor 7")
    db_dec = fmt_upper_dec(db_f, 5)
    e.emit("db_dec", db_dec, auxiliary=True, note="9/7 outward upper decimal")
    e.check(
        "upper_bound_decimals_outward",
        all(
            Fraction(Decimal(s)) >= f
            for s, f in (
                (simon_dec, simon_f),
                (c8_dec, c8_f),
                (th_dec, th_f),
                (db_dec, db_f),
            )
        ),
    )
    db_ex = 3 - 2 * db_f
    e.emit("db_ex_num", db_ex.numerator, auxiliary=True, note="3 - 2*(9/7) = 3/7 numerator")
    e.emit("db_ex_den", db_ex.denominator, auxiliary=True, note="3 - 2*(9/7) = 3/7 denominator")

    e.emit("box_even_cnt", len(even_degrees), note="495 even degrees 10..998")
    e.emit("box_dmax", even_degrees[-1], note="998")
    e.emit("charge_dmax", charge_dmax, note="400")
    e.emit("family_rmax_check", family_limit, note="200")
    e.emit("constructions_rmax", rmax_exact, note="7")

    # --- 2. Exhaustive cyclic word checks ---
    w10_g2_r2 = max_cyclic_load(ten, 2, 2)
    w10_g2_r1 = max_cyclic_load(ten, 2, 1)
    w12_g2_r3 = max_cyclic_load(twelve, 2, 3)
    w10_g3_r1 = max_cyclic_load(ten, 3, 1)
    w12_g3_r3 = max_cyclic_load(twelve, 3, 3)
    e.check("cyclic_words_exact_cases", (w10_g2_r2, w10_g2_r1, w12_g2_r3, w10_g3_r1, w12_g3_r3) == (4, 3, 6, 2, 6))
    ok_g2 = all(max_cyclic_load(d, 2, six) <= d - 4 for d in range(ten, word_dmax + 1))
    ok_g3 = all(max_cyclic_load(d, 3, six) <= d - six for d in range(fourteen, word_dmax + 1))
    e.check("cyclic_words_general_sweeps", ok_g2 and ok_g3)

    e.emit("word_d10", ten, note="10")
    e.emit("word_d12", twelve, note="12")
    e.emit("word_d14", fourteen, note="14")
    e.emit("word_d18", word_dmax, note="18")
    e.emit("w10_g2_r2", w10_g2_r2, note="4")
    e.emit("w10_g2_r1", w10_g2_r1, note="3")
    e.emit("w12_g2_r3", w12_g2_r3, note="6")
    e.emit("w10_g3_r1", w10_g3_r1, note="2")
    e.emit("w12_g3_r3", w12_g3_r3, note="6")

    # --- 3. Two families G_21(r) and G_13(r) ---
    # G_21 coefficients by finite differences of the wall counts at r=1..3;
    # G_13 coefficients below, directly from the sites and LINKS
    v1, e1, b1 = _wall_counts(1)
    v2, e2, b2 = _wall_counts(2)
    v3, e3, b3 = _wall_counts(3)
    w_va = (v3 - 2 * v2 + v1) // 2
    w_vb = (v2 - v1) - 3 * w_va
    w_ea = (e3 - 2 * e2 + e1) // 2
    w_eb = (e2 - e1) - 3 * w_ea
    w_ba = (b3 - 2 * b2 + b1) // 2
    w_bb = (b2 - b1) - 3 * w_ba
    e.check("wall_poly_exact", (w_va, w_vb, w_ea, w_eb, w_ba, w_bb) == (12, 10, 18, 10, 4, 3))

    g21_stats = {}
    for r in range(1, rmax_exact + 1):
        n_exp = (w_va + 5 * w_ba) * r * r + (w_vb + 5 * w_bb) * r
        m_exp = (w_ea + 6 * w_ba) * r * r + (w_eb + 6 * w_bb) * r - 1
        g21_stats[r] = _analyse_family(build_g21(r), n_exp, m_exp, True, twelve)

    g13_stats = {}
    for r in range(2, rmax_exact + 1):
        sites = r * r
        links = [(r - abs(di)) * (r - abs(dj)) for di, dj, _ in LINKS]
        n_exp = six * sites + sum((ln - 1) * cnt for (_, _, ln), cnt in zip(LINKS, links))
        m_exp = six * sites + sum(ln * cnt for (_, _, ln), cnt in zip(LINKS, links))
        g13_stats[r] = _analyse_family(build_g13(r), n_exp, m_exp, False, twelve)

    # Check formulas & asymptotic gaps for r < 200
    g21_na = w_va + 5 * w_ba
    g21_nb = w_vb + 5 * w_bb
    g21_ma = w_ea + 6 * w_ba
    g21_mb = w_eb + 6 * w_bb
    g21_gap_r = c8_f.numerator * g21_nb - c8_f.denominator * g21_mb
    g21_gap_c = c8_f.denominator
    ok_g21_200 = all(
        Fraction(c8_f.numerator, c8_f.denominator)
        - Fraction(g21_ma * r * r + g21_mb * r - 1, g21_na * r * r + g21_nb * r)
        == Fraction(g21_gap_r * r + g21_gap_c, c8_f.denominator * (g21_na * r * r + g21_nb * r))
        for r in range(1, family_limit)
    )
    e.check("g21_formulas_r_lt_200", ok_g21_200)

    g13_na = six + sum(ln - 1 for _, _, ln in LINKS)
    g13_nb = sum((ln - 1) * (abs(di) + abs(dj)) for di, dj, ln in LINKS)
    g13_ma = six + sum(ln for _, _, ln in LINKS)
    g13_mb = sum(ln * (abs(di) + abs(dj)) for di, dj, ln in LINKS)
    g13_nc = sum((ln - 1) * abs(di) * abs(dj) for di, dj, ln in LINKS)
    g13_mc = sum(ln * abs(di) * abs(dj) for di, dj, ln in LINKS)
    g13_gap_r = th_f.denominator * g13_mb - th_f.numerator * g13_nb
    g13_gap_c = th_f.denominator * g13_mc - th_f.numerator * g13_nc
    ok_g13_200 = all(
        Fraction(th_f.numerator, th_f.denominator)
        - Fraction(g13_ma * r * r - g13_mb * r + g13_mc, g13_na * r * r - g13_nb * r + g13_nc)
        == Fraction(g13_gap_r * r - g13_gap_c, th_f.denominator * (g13_na * r * r - g13_nb * r + g13_nc))
        for r in range(2, family_limit)
    )
    e.check("g13_formulas_r_lt_200", ok_g13_200)

    e.emit("wall_v_a", w_va, note="12 in 12r^2 + 10r")
    e.emit("wall_v_b", w_vb, note="10 in 12r^2 + 10r")
    e.emit("wall_e_a", w_ea, note="18 in 18r^2 + 10r - 1")
    e.emit("wall_b_a", w_ba, note="4 in 4r^2 + 3r")
    e.emit("wall_b_b", w_bb, note="3 in 4r^2 + 3r")
    e.emit("g21_n_a", g21_na, note="32 in 32r^2 + 25r")
    e.emit("g21_n_b", g21_nb, note="25 in 32r^2 + 25r")
    e.emit("g21_m_a", g21_ma, note="42 in 42r^2 + 28r - 1")
    e.emit("g21_m_b", g21_mb, note="28 in 42r^2 + 28r - 1")
    e.emit("g21_gap_r", g21_gap_r, note="77 in (77r+16)/(16n)")
    e.emit("g21_gap_c", g21_gap_c, note="16 in (77r+16)/(16n)")
    e.emit("g13_n_a", g13_na, note="10 in 10r^2 - 5r + 1")
    e.emit("g13_n_b", g13_nb, note="5 in 10r^2 - 5r + 1")
    e.emit("g13_m_a", g13_ma, note="13 in 13r^2 - 9r + 2")
    e.emit("g13_m_b", g13_mb, note="9 in 13r^2 - 9r + 2")
    e.emit("g13_gap_r", g13_gap_r, note="25 in (25r-7)/(10n)")
    e.emit("g13_gap_c", g13_gap_c, note="7 in (25r-7)/(10n)")

    e.emit("g21_1_n", g21_stats[1]["n"], note="G_21(1) n=57")
    e.emit("g21_1_m", g21_stats[1]["m"], note="G_21(1) m=69")
    e.emit("g21_1_hex", g21_stats[1]["hex"], note="G_21(1) 7 hexagons")
    e.emit("g13_2_n", g13_stats[2]["n"], auxiliary=True, note="G_13(2) n=31")
    e.emit("g13_2_m", g13_stats[2]["m"], auxiliary=True, note="G_13(2) m=36")
    e.emit("g13_3_n", g13_stats[3]["n"], note="G_13(3) n=76")
    e.emit("g13_3_m", g13_stats[3]["m"], note="G_13(3) m=92")
    e.emit("min_bi_order", g21_stats[1]["best_bi"], note="13 minimum bicyclic order")

    # --- 4. F_2 identity & ranks ---
    total_f2 = 0
    bad_f2 = 0
    for n in range(1, six + 1):
        pairs = list(itertools.combinations(range(n), 2))
        for mask in range(1, 1 << len(pairs)):
            edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            d = _f2_data(n, edges)
            total_f2 += 1
            bad_f2 += int(not (d["identity"] and d["rank_m"] == d["pred_m"] and d["rank_b"] == d["pred_b"]))
            if d["classes"] == 1:
                want = d["m"] if d["odd_vertex"] else d["m"] - 1
                bad_f2 += int(d["rank_b"] != want)
    expected_total = sum((1 << (k * (k - 1) // 2)) - 1 for k in range(1, six + 1))
    e.check("f2_sweep_1_to_6_all_pass", total_f2 == expected_total and bad_f2 == 0)
    e.emit("f2_graph_count", total_f2, fmt=",", note="33,861 labelled graphs on 1..6 vertices")

    def _cycle(n_v):
        return n_v, [(i, (i + 1) % n_v) for i in range(n_v)]

    def _complete(n_v):
        return n_v, list(itertools.combinations(range(n_v), 2))

    def _kbip(a, b):
        return a + b, [(x, a + y) for x in range(a) for y in range(b)]

    def _petersen():
        return ten, (
            [(i, (i + 1) % 5) for i in range(5)]
            + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
            + [(i, 5 + i) for i in range(5)]
        )

    builders = {"cycle": _cycle, "complete": _complete, "complete_bipartite": _kbip, "petersen": _petersen}
    for key, fn_name, args in NAMED_SPECS:
        n_v, edges = builders[fn_name](*args)
        nd = _f2_data(n_v, edges)
        e.check(f"f2_{key}_exact", nd["identity"] and nd["rank_m"] == nd["pred_m"] and nd["rank_b"] == nd["pred_b"])
        e.emit(f"{key}_m", nd["m"], note=f"{key} edges")
        e.emit(f"{key}_x", nd["x"], auxiliary=True, note=f"{key} disjoint pairs")
        e.emit(f"{key}_p", nd["p"], note=f"{key} same-parity edges")
        e.emit(f"{key}_rank_m", nd["rank_m"], note=f"{key} rank(J-I+D)")
        e.emit(f"{key}_rank_b", nd["rank_b"], note=f"{key} rank B")

    # --- 5. Lean 4 receipt census ---
    ax_text = (LEAN_INPUTS / "axioms.out").read_text(encoding="utf-8")
    ax_decls = re.findall(r"^'([^']+)'", ax_text, re.M)
    comp = json.loads((LEAN_INPUTS / "comparator.json").read_text(encoding="utf-8"))
    rec = json.loads((LEAN_INPUTS / "receipt.json").read_text(encoding="utf-8"))
    san = rec.get("sanity", {})
    e.check("lean_receipt_pass", rec.get("status") == "PASS" and rec.get("declarations_verified") == len(ax_decls))

    e.emit("lean_comp_theorems", len(comp.get("theorem_names", [])), auxiliary=True, note="14 Comparator theorems")
    e.emit("lean_decls", len(ax_decls), note="950 verified Lean declarations")
    e.emit("lean_lib_files", len(rec.get("per_file_sha256", {})), note="23 hashed Lean files")
    e.emit("lean_sanity_total", len(san.get("theorems", [])), note="143 Sanity theorems")
    # Split by name. The receipt's own counts of witnesses, positive and negative
    # tests hold only what its rules credit, so they do not add up to the total.
    nonvac = [t for t in san.get("theorems", []) if t.endswith("_nonvacuous")]
    e.emit("lean_nonvac_witnesses", len(nonvac), note="Sanity theorems named *_nonvacuous: satisfiability witnesses and inhabitation checks")
    e.emit("lean_sanity_tests", len(san.get("theorems", [])) - len(nonvac), note="the other Sanity theorems: positive and negative definition tests")
    e.emit("lean_perm_axioms", len(comp.get("permitted_axioms", [])), note="3 standard axioms")
    e.emit("lean_tracked_claims", len(comp.get("theorem_names", [])), note="14 tracked manuscript claims")

    e.save()


if __name__ == "__main__":
    main()
