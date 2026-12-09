# An Edge Bound of 21/16 for Thrackles Without 8-Cycles, Bounds Under Further Excluded Subgraphs, and Limits of the Local Method

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/conway-thrackle
- **Repository:** https://github.com/mathdiscoveries/conway-thrackle
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **G. Cairns, Y. Nikolayevsky**, *"Bounds for generalized thrackles"* ([doi:10.1007/PL00009495](https://doi.org/10.1007/PL00009495)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). The bound m <= 3(n - 1)/2 (Sec. 1, Sec. 6).
- **G. Cairns, Y. Nikolayevsky**, *"Generalized thrackle drawings of non-bipartite graphs"* ([doi:10.1007/s00454-008-9095-5](https://doi.org/10.1007/s00454-008-9095-5)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Parity embeddings of non-bipartite thrackleable graphs in the projective plane, cited via `simon2026` Theorem E(iii) (Sec. 3).
- **R. Fulek, J. Pach**, *"A computational approach to Conway's thrackle conjecture"* ([doi:10.1016/j.comgeo.2011.02.001](https://doi.org/10.1016/j.comgeo.2011.02.001)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). The bound 167n/117 < 1.428n (Theorem 2) and generalized dumbbells DB(c_0, c'_0, l) (Sec. 1, Sec. 6).
- **R. Fulek, J. Pach**, *"Thrackles: an improved upper bound"* ([arXiv:1708.08037](https://arxiv.org/abs/1708.08037), [doi:10.1016/j.dam.2018.12.025](https://doi.org/10.1016/j.dam.2018.12.025)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). The bound 1.3984n for n > 3 (Theorem 1) (Sec. 1, Sec. 6). Preprint: https://arxiv.org/abs/1708.08037 (arXiv:1708.08037).
- **L. Lovász, J. Pach, M. Szegedy**, *"On Conway's thrackle conjecture"* ([doi:10.1007/PL00009322](https://doi.org/10.1007/PL00009322)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Excluded 4-cycle, plane embeddings of bipartite thrackles (cited via `simon2026` Theorem E(i)-(ii)), and 2n - 3 (Sec. 1, Sec. 3, Sec. 6).
- **J. Pammer**, *"Rotation systems and good drawings"* ([doi:10.3217/7hsbt-14135](https://doi.org/10.3217/7hsbt-14135)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Observation 5.16 (stated as Theorem P in `simon2026`): every thrackle on at most 12 vertices satisfies m <= n (Sec. 1, Sec. 3, Sec. 6).
- **T. Scoppetto**, *"Another brick in the wall: a computationally assisted proof of an improved upper bound for thrackles"* ([arXiv:2610.17508](https://arxiv.org/abs/2610.17508)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). (matrices B_v, B_c, B^T B = J - I + D for thrackles) and the 18(n - 1)/13 bound (Sec. 1, Sec. 6).
- **D. G. Simon**, *"Conway's thrackle conjecture: a new upper bound of 4n/3"* ([arXiv:2610.31589](https://arxiv.org/abs/2610.31589)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 1 (4(n - 1)/3), Theorem P, Theorem 2 (Theorem E here), Lemma 3 (including Lemma 3(i), Lemma 3(ii), Lemma 3(iii)), Lemma 4, Lemma 5, Lemma 6, and Proposition 7 (limit of local method).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review through the Palomar submission pipeline have not yet been run.
