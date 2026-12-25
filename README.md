# Twelve-Vertex Local Discharging Bounds for Thrackles Without 8-Cycles, Sharp Plane Families, and Scoppetto's Mod-2 Matrix Ranks

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/conway-thrackle
- **Repository:** https://github.com/mathdiscoveries/conway-thrackle
- **License:** Apache-2.0

## Coverage

Of the 5 main results, Lean proves 3 in full and the two edge bounds (`thm_c8` and `thm_theta`) given published theorems of Pammer and Simon: Pammer's theorem on thrackles with at most 12 vertices, and two results stated by Simon (no 4-cycle, and embeddings in the sphere or projective plane). Of all 14 claims, 11 are proved in full and 3 given these results; the third is `lem_reduce`, which takes the no-4-cycle theorem. `lem_words` and `prop_core` concern an embedding that has the properties of Lemma S and the 12-vertex property, as their statements say.

## Build and Check

```bash
lake build
lake build ConwayThrackle.Verify
lake build ConwayThrackle.Sanity
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library). The audit modules `ConwayThrackle.Verify` (950 explicitly queried declarations; unqueried auxiliary declarations such as `CellularEmbedding.faceDeg` remain in the library) and `ConwayThrackle.Sanity` (143 checks including 9 hypothesis-satisfiability witnesses, 6 parameter/binder-inhabitation checks, 67 positive tests, and 61 negative tests) build via the commands above. To run the external Palomar Comparator check on `Challenge.lean` and `Solution.lean` locally, invoke the external Palomar `comparator` binary against `comparator.json` in this directory (for example, `comparator comparator.json`); independent Palomar Comparator verification in the submission pipeline is pending submission (`ConwayThrackle/receipt.json` records local specification comparisons).

## Prior Work and Antecedents

- **G. Cairns, Y. Nikolayevsky**, *"Bounds for generalized thrackles"* ([doi:10.1007/PL00009495](https://doi.org/10.1007/PL00009495)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). The bound m <= 3(n - 1)/2 (Sec. 1, Sec. 6).
- **G. Cairns, Y. Nikolayevsky**, *"Generalized thrackle drawings of non-bipartite graphs"* ([doi:10.1007/s00454-008-9095-5](https://doi.org/10.1007/s00454-008-9095-5)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Parity embeddings of non-bipartite thrackleable graphs in the projective plane, cited via `simon2026` Theorem E(iii) (Sec. 3).
- **R. Fulek, J. Pach**, *"A computational approach to Conway's thrackle conjecture"* ([doi:10.1016/j.comgeo.2011.02.001](https://doi.org/10.1016/j.comgeo.2011.02.001)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). The bound 167n/117 < 1.428n (Theorem 2) and generalized dumbbells DB(c_0, c'_0, l) (Sec. 1, Sec. 6).
- **R. Fulek, J. Pach**, *"Thrackles: an improved upper bound"* ([arXiv:1708.08037](https://arxiv.org/abs/1708.08037), [doi:10.1016/j.dam.2018.12.025](https://doi.org/10.1016/j.dam.2018.12.025)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). The bound 1.3984n for n > 3 (Theorem 1) (Sec. 1, Sec. 6). Preprint: https://arxiv.org/abs/1708.08037 (arXiv:1708.08037).
- **L. Lovász, J. Pach, M. Szegedy**, *"On Conway's thrackle conjecture"* ([doi:10.1007/PL00009322](https://doi.org/10.1007/PL00009322)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Excluded 4-cycle, plane embeddings of bipartite thrackles (cited via `simon2026` Theorem E(i)-(ii)), and 2n - 3 (Sec. 1, Sec. 3, Sec. 6).
- **J. Pammer**, *"Rotation systems and good drawings"* ([doi:10.3217/7hsbt-14135](https://doi.org/10.3217/7hsbt-14135)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Observation 5.16 (stated as Theorem P in `simon2026`): every thrackle on at most 12 vertices satisfies m <= n (Sec. 1, Sec. 3, Sec. 6).
- **T. Scoppetto**, *"Another brick in the wall: a computationally assisted proof of an improved upper bound for thrackles"* ([arXiv:2610.17508](https://arxiv.org/abs/2610.17508)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). (matrices B_v, B_c, B^T B = J - I + D for thrackles) and the 18(n - 1)/13 bound (Sec. 1, Sec. 6).
- **D. G. Simon**, *"Conway's thrackle conjecture: a new upper bound of 4n/3"* ([arXiv:2610.31589](https://arxiv.org/abs/2610.31589)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 1 (4(n - 1)/3), Theorem P, Theorem 2 (Theorem E here), Lemma 3 (including Lemma 3(i), Lemma 3(ii), Lemma 3(iii)), Lemma 4, Lemma 5, Lemma 6, and Proposition 7 (limit of local method).
- **I. Filković**, *"Conway's thrackle conjecture: an upper bound of 5n/4"* ([doi:10.5281/zenodo.24712139](https://doi.org/10.5281/zenodo.24712139)) — Unrefereed computer-assisted SAT + Lean LRAT preprint dated December 1, 2026 (one day before our initial deposit; external LRAT artifact not pinned in this repository), reporting `m <= n` for `n <= 16` and `m <= floor(5(n - 1)/4)` for all thrackleable graphs with `n >= 5` (superseding `thm_c8` and `thm_theta` as edge bounds for `n >= 5` if verified).
- **C. Xiang**, *"Conway's Thrackle Conjecture for n <= 14 and the Sharp 5/4 Upper Bound via Formally Verified SAT Proofs"* ([doi:10.5281/zenodo.24792751](https://doi.org/10.5281/zenodo.24792751)) — Unrefereed computer-assisted SAT preprint reporting `m <= n` for `n <= 14`, five `15`- and `16`-vertex dumbbells non-thrackleable, and `m <= floor(5(n - 1)/4)` for `n >= 5` (Zenodo API record and abstract read).
- **X. Song**, *"Computational certificates for the 87/70 thrackle bound: download and verification guide"* ([doi:10.5281/zenodo.24785780](https://doi.org/10.5281/zenodo.24785780)) — Unrefereed certificate archive accompanying *Decagon pairs and an improved upper bound for thrackleable graphs*, reporting `m <= floor((87n - 90)/70)` for `n >= 6` (Zenodo API record and abstract read).
- **T. Correia**, *"Plane Thrackles on at Least Six Vertices Have at Most (1991n-2058)/1602 Edges (Computer-Assisted)"* ([doi:10.5281/zenodo.24876550](https://doi.org/10.5281/zenodo.24876550)) — Unrefereed computer-assisted preprint reporting plane-thrackle bound `m <= floor(min((87n - 90)/70, (1991n - 2058)/1602))` for `n >= 6` importing exclusions of Filković and Song (Zenodo API record and abstract read).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `ConwayThrackle/Verify.lean`, and local specification comparisons recorded in `ConwayThrackle/receipt.json`) have been run; independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` and automated editorial review take place in the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
