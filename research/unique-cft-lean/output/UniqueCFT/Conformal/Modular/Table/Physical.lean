module

public import UniqueCFT.Conformal.Modular.Table.Reserve
public import UniqueCFT.Conformal.Modular.Table.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Physical sufficient conditions for the vertical translation law.
The test algebras, matrix tables, upper modular limit and the geometric
subsequence are obtained in the proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Geometry.Wedge Geometry.RayCut Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {R c : ℝ} {f : Profile}

/-- A pulse approximation before any modular operators are introduced.
The spectral bins and test vectors do not occur among the hypotheses. -/
structure Physical (S : System H) (R : ℝ) (f : Profile) where
  background : ℕ → Profile
  continuous : ∀ j, Continuous (background j)
  growth : ∀ j, Subquadratic (background j)
  C : ℝ
  positive : 0 < C
  lower : ∀ j y, -C * (1 + y ^ 2) ≤ background j y
  upper : ∀ j y, background j y ≤ y ^ 2 / (2 * R)
  probe : ℕ → VonNeumannAlgebra H
  approximable : ∀ j, Approximable (probe j)
  apart : ∀ j, Apart (S.net.cut (f + background j)).commutant (probe j)
  domain : ℕ → Set Point
  disk : ∀ j, central R ⊆ domain j
  identifies : ∀ j, (join (S.net.cut (background j)).commutant (probe j)).commutant =
    S.net.alg (domain j)
  covers : Covers R domain
  enclosure : Enclosure (2 * R) domain
  charge : Tendsto (fun j => chargeAt S.modular.vacuum (S.net.cut (background j)).commutant
    (S.net.cut (f + background j)).commutant (probe j)) atTop (𝓝 0)

theorem tube_cyclic (d : Flat S) (hR : 0 < R) :
    Cyclic (S.net.alg (tube (2 * R) (2 * R) (2 * R))) S.modular.vacuum := by
  apply d.cyclic _ (isOpen_tube _ _ _)
  refine ⟨(R, 0, R), mem_tube.mpr ?_⟩
  dsimp only
  simp only [show 2 * R - R = R by ring, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact ⟨hR, by linarith, mul_pos hR hR, mul_neg_of_neg_of_pos (by linarith) hR⟩

/-- Canonical intrinsic motion of the cut tube in the limiting rest frame. -/
def tubeFlow (d : Flat S)
    (hr : Realized S.modular (S.net.cut 0)) (hR : 0 < R) :=
  boostFlow (tube_cyclic d hR) (tube_cocyclic hr (by positivity) _)

theorem Physical.family (p : Physical S R f) (d : Flat S)
    (D : CutData S) (hr : Realized S.modular (S.net.cut 0))
    (hR : 0 < R) (hreg : RightRegular (fun t => S.net.alg (tube 0 t t)) (2 * R))
    (hf : S.Exact f) (hf₀ : 0 ≤ f) (hf₁ : ∀ y, f y ≤ R / 8) :
    Nonempty (Family S (tubeFlow d hr hR) f) := by
  let F (j : ℕ) := (physical_frame d hR hf hf₀ hf₁
    (p.continuous j) (p.growth j) (p.upper j) (p.approximable j)
    (p.apart j) (p.disk j) (p.identifies j)).some
  refine ⟨{
    background := p.background
    continuous := p.continuous
    growth := p.growth
    probe := p.probe
    frame := F
    interior := S.net.alg (inside p.C)
    exterior := S.net.alg (outside R)
    inside := Eventually.of_forall fun j =>
      common_interior D (p.continuous j) (p.growth j) (p.lower j)
    outside := Eventually.of_forall fun j =>
      common_exterior (p.disk j) (p.upper j) hf₁ (p.identifies j)
    interior_dense := d.cyclic _ (inside_open _) (inside_nonempty p.positive)
    exterior_dense := d.cyclic _ (outside_open R) (outside_nonempty hR)
    limit := tube_limit F hR D.covariant hreg p.identifies p.covers p.enclosure
      (tube_cyclic d hR) (tube_cocyclic hr (by positivity) _)
    charge := p.charge }⟩

theorem physical_vertical (d : Flat S)
    (D : CutData S) (v : Vacuum S.modular.vacuum) (hr : Realized S.modular (S.net.cut 0))
    (hR : 0 < R) (hreg : RightRegular (fun t => S.net.alg (tube 0 t t)) (2 * R))
    (hc : 0 < c) (hb : c ≤ R / 8) (hp : ∀ n, Nonempty (Physical S R (plateau c n)))
    (s t : ℝ) :
    tubeFlow d hr hR s * S.weyl.vertical t =
      S.weyl.vertical (Real.exp s * t) * tubeFlow d hr hR s :=
  vertical v hr D hc (boostFlow_continuous _ _) (fun n =>
    (hp n).some.family d D hr hR hreg
      (D.exact_bounded (plateau.continuous c n) (plateau.bounded hc.le n))
      (fun y => (plateau.bounds hc.le n y).1)
      (fun y => (plateau.bounds hc.le n y).2.trans hb)) s t

end UniqueCFT.Modular.Table
end
