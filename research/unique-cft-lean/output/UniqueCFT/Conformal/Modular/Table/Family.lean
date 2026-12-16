module

public import UniqueCFT.Conformal.Modular.Table.Limit

/-! Geometric input for the four-corner argument. The hypotheses concern
the target algebras, a common pair of cyclic test algebras, and one
strong modular limit. There are no finite spectrum hypotheses here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Geometry.Wedge Entropy.PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Physical hypotheses on a sequence of pairs of cuts and their probes. -/
structure Family (S : System H) (A : Flow (Motion H)) (f : Profile) where
  background : ℕ → Profile
  continuous : ∀ j, Continuous (background j)
  growth : ∀ j, Subquadratic (background j)
  probe : ℕ → VonNeumannAlgebra H
  frame : ∀ j, Frame S.modular.vacuum (S.net.cut (background j)).commutant
    (S.net.cut (f + background j)).commutant (probe j)
  interior : VonNeumannAlgebra H
  exterior : VonNeumannAlgebra H
  inside : ∀ᶠ j in atTop, interior ≤ (S.net.cut (background j)).commutant
  outside : ∀ᶠ j in atTop,
    exterior ≤ (join (S.net.cut (f + background j)).commutant (probe j)).commutant
  interior_dense : Cyclic interior S.modular.vacuum
  exterior_dense : Cyclic exterior S.modular.vacuum
  limit : ∀ t, StrongLimit (fun j => (frame j).unmodified t) atTop (A t)
  charge : Tendsto (fun j => chargeAt S.modular.vacuum (S.net.cut (background j)).commutant
    (S.net.cut (f + background j)).commutant (probe j)) atTop (𝓝 0)

namespace Family

variable {S : System H} {A : Flow (Motion H)} {f : Profile} (F : Family S A f)

abbrev small (j : ℕ) := (S.net.cut (F.background j)).commutant

abbrev large (j : ℕ) := (S.net.cut (f + F.background j)).commutant

theorem small_motion (hr : Realized S.modular (S.net.cut 0)) (j : ℕ) (t : ℝ) :
    (F.frame j).small t = S.atCut (F.background j) t :=
  action_commutant (realized_cut hr (F.continuous j) (F.growth j)) _ _ t

theorem large_motion (hr : Realized S.modular (S.net.cut 0)) (he : S.Exact f) (j : ℕ) (t : ℝ) :
    (F.frame j).large t = S.atCut (f + F.background j) t :=
  action_commutant ((realized_cut hr (F.continuous j) (F.growth j)).path
    (he.path (F.growth j) (F.continuous j))) _ _ t

/-- A summable cost bound on a single outer subsequence, including when
some initial information gains are infinite. -/
theorem select :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j,
      chargeAt S.modular.vacuum (F.small (φ j)) (F.large (φ j)) (F.probe (φ j)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
  apply extraction_forall_of_eventually (P := fun j n =>
    chargeAt S.modular.vacuum (F.small n) (F.large n) (F.probe n) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ j))
  intro j
  exact F.charge.eventually_le_const (ENNReal.ofReal_pos.mpr (by positivity))

def orbit (Ω : H) (M : VonNeumannAlgebra H) : Set H :=
  Set.range fun x : M => (x.val : H →L[ℂ] H) Ω

/-- The witness bound depends only on the two fixed tests. Both indices
of the approximating family are quantified after this bound. -/
theorem comparison [TopologicalSpace.SeparableSpace H]
    (hΩ : ‖S.modular.vacuum‖ = 1) (hr : Realized S.modular (S.net.cut 0)) (he : S.Exact f)
    (e : ∀ j, Exhaustion S.modular.vacuum (F.small j) (F.large j) (F.probe j))
    (t : ℝ) {x z y : H} (hx : x ∈ orbit S.modular.vacuum F.interior)
    (hz : z ∈ orbit S.modular.vacuum F.interior) (hy : y ∈ orbit S.modular.vacuum F.exterior) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ j in atTop,
      Corner.Four S.modular.vacuum ((F.frame j).modified t x) ((F.frame j).unmodified t z)
        (S.atCut (f + F.background j) t x) (S.atCut (F.background j) t z)
        y K (fun m => (e j).defect hΩ m t) := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨d, rfl⟩ := hy
  refine ⟨‖a.val‖ * 3 + ‖d.val‖, by positivity, ?_⟩
  filter_upwards [F.inside, F.outside] with j hi ho
  rw [← F.small_motion hr j t, ← F.large_motion hr he j t]
  exact (F.frame j).four (e j) hΩ (hi a.property) (hi b.property) (ho d.property) t

end Family
end UniqueCFT.Modular.Table
end
