module

public import UniqueCFT.Lattice.Strip.Window.Subselection
public import UniqueCFT.Lattice.Strip.Window.Interior.Panel

/-! The fixed rectangular comparison requires only localization on
admissible patches. Intermediate rectangles provide the requisite
positive margin on both sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Entropy.Sweep Planar Filter QFTModel.Ising3D Metric Set
open Coupling (globalGerm)
open QFTModel.Ising3D.QuantumFieldTheory

namespace Panels

variable (p : Panels) (θ : Circle)

private theorem open_rectangle (a b c d : ℝ) :
    IsOpen {z : ℂ | c < z.im ∧ z.im < d ∧ a < z.re ∧ z.re < b} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))

theorem left_open : IsOpen (p.left θ) :=
  (open_rectangle _ _ _ _).preimage (rotation θ).continuous

theorem right_open : IsOpen (p.right θ) :=
  (open_rectangle _ _ _ _).preimage (rotation θ).continuous

theorem left_bounded : Bornology.IsBounded (p.left θ) :=
  (rotation θ).isometry.antilipschitzWith.isBounded_preimage (p.first_window _).bounded

theorem right_bounded : Bornology.IsBounded (p.right θ) :=
  (rotation θ).isometry.antilipschitzWith.isBounded_preimage (p.second_window _).bounded

variable {p} {q : Panels}

theorem Inside.closures (h : p.Inside q) :
    closure (p.left θ) ⊆ q.left θ ∧ closure (p.right θ) ⊆ q.right θ := by
  obtain ⟨δ,hd,he⟩ := h.clearance
  constructor
  · intro z hz
    obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hz _ hd
    exact (he (rotation θ w) (rotation θ z) (by
      rw [LinearIsometryEquiv.dist_map,dist_comm]; exact hw'.le)).1 hw
  · intro z hz
    obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hz _ hd
    exact (he (rotation θ w) (rotation θ z) (by
      rw [LinearIsometryEquiv.dist_map,dist_comm]; exact hw'.le)).2 hw

end Panels

variable {ν : CriticalState} {norm : NormalizationTest} {a K : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν norm a μ) (D : Records μ)
    (hK : Tendsto K atTop atTop) (ha : ∀ᶠ n in atTop, a n = (K n)⁻¹)
    (ho : PatchLocalization a (vacuum globalGerm μ.toMeasure) D.net)

include hμ hK ha ho

theorem PatchLocalization.panel (ω : Circle × ℂ) (hω : ω.2 ∈ Sweep.cell)
    {p q : Panels} (h : p.Inside q) :
    Locates (fun n => p.sample ω (K n)) (vacuum globalGerm μ.toMeasure)
      (D.net (q.left ω.1)) (D.net (q.right ω.1)) := by
  obtain ⟨h₁,h₂⟩ := h.middle
  obtain ⟨hp,hq,_⟩ := h₁.sampled hK ha hω
  obtain ⟨hi,hj⟩ := h₂.closures ω.1
  exact ho.within_open (norm_vacuum _ _) (D.local_of_limit (ν := ν) hμ).isotone
    (q.left_open _) (q.right_open _) (Interior.panel_disjoint _ _)
    ((p.middle q).left_open _) ((p.middle q).right_open _)
    ((p.middle q).left_bounded _) ((p.middle q).right_bounded _) hi hj hp hq

theorem trials_of_limit : Trials (vacuum globalGerm μ.toMeasure) D.net K where
  unit := norm_vacuum _ _
  inner ω hω p q h := by
    obtain ⟨_,_,hu,hw⟩ := h.sampled hK ha hω
    exact Interior.recovers_of_limit (ν := ν) hμ D _ (Interior.panel_disjoint p ω.1) hu hw
  outer ω hω _ _ h := ho.panel (ν := ν) hμ D hK ha ω hω h

omit hμ hK ha ho in
theorem actual_trials (r : UniqueCFT.Transfer.Realization ν norm a μ) (D : Records μ)
    (hK : Tendsto K atTop atTop) (ha : ∀ᶠ n in atTop, a n = (K n)⁻¹)
    (ho : PatchLocalization a (vacuum globalGerm μ.toMeasure) D.net) :
    Trials (vacuum globalGerm μ.toMeasure) D.net K :=
  trials_of_limit (ν := ν) r.limit D hK ha ho

end UniqueCFT.StripWindow
end
