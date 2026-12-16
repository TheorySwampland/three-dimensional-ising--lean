module

public import IsingI.Barrier.Cut
public import IsingI.Barrier.Compensation
public import IsingI.Barrier.Response
public import IsingI.Barrier.Patch
public import IsingI.Barrier.Point

/-!
# Finite-volume separator estimates

The finite ferromagnet uses the directed couplings and Gibbs measure of
Ding–Song–Sun. The cut predicate is equivalent to absence of a path between
the two supports outside the separator (`separates_iff_no_path`).

* `cross_pressure` and `cross_pressure_sInf` prove (8), with an attained minimum.
* `compensation` also bounds the magnetization of each active site.
* `patch_bound` proves (9) with constant 16 for any finite patch cover.
* `response` and `response_sSup` prove the witness and supremum forms of (10).
* `point_bound` proves (11) for the exact maximum and minimum on the separator.
-/
