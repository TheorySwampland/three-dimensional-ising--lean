module

public import UniqueCFT.Analysis.Rigidity.Profile.Configuration
public import UniqueCFT.Analysis.Rigidity.Profile.Bound
public import UniqueCFT.Analysis.Quadrature.Product

/-! A smooth weight for integrating one extra point of a separated
configuration. In a neighborhood of each point either the kernel is
smooth or the weight is identically zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped ContDiff Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V}
    {v : Vector → Point ι} {g : Vector → ℝ} {B : ℕ → ℝ} {ε R : ℝ}

structure Window (δ : Gap ι) (v : Vector → Point ι) (g : Vector → ℝ) (B : ℕ → ℝ)
    (ε R : ℝ) : Prop where
  continuous : Continuous v
  axis : ∀ i : Fin 3, ∃ j : ι, ∀ x : Vector, ∀ t : ℝ,
    v (x+t • Pi.single i 1) = v x + t • Pi.single j 1
  smooth : ContDiff ℝ ∞ g
  bound : ∀ (p : ℕ) (i : Fin 3) (x : Vector),
    ‖iteratedDeriv p (fun t : ℝ => g (x+t • Pi.single i 1)) 0‖ ≤ B p / ε^p
  support : ∀ x, g x ≠ 0 → ‖x‖ ≤ R ∧ ‖v x‖ ≤ R ∧ ε ≤ δ.val (v x)

namespace Window

variable (w : Window δ v g B ε R)

include w in
theorem cases (x : Vector) :
    (‖x‖ ≤ R ∧ ‖v x‖ ≤ R ∧ ε ≤ δ.val (v x)) ∨ g =ᶠ[𝓝 x] fun _ => 0 := by
  let S := {z : Vector | ‖z‖ ≤ R ∧ ‖v z‖ ≤ R ∧ ε ≤ δ.val (v z)}
  have hs : IsClosed S := (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le w.continuous.norm continuous_const).inter
      (isClosed_le continuous_const (δ.continuous.comp w.continuous)))
  by_cases hx : x ∈ S
  · exact Or.inl hx
  right
  filter_upwards [hs.isOpen_compl.mem_nhds hx] with z hz
  exact not_ne_iff.mp fun h => hz (w.support z h)

variable [CompleteSpace V] (h : Scheme b δ C f) (he : 0 < ε)

include w h he

theorem continuous_weight :
    Continuous (fun x => g x • kernel b C f (v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases w.cases x with ⟨_,_,hx⟩ | hx
  · have hu : v x ∈ δ.region := he.trans_le hx
    exact w.smooth.continuous.continuousAt.smul
      ((h.smooth.continuousOn.continuousAt (δ.region_open.mem_nhds hu)).comp w.continuous.continuousAt)
  refine (continuousAt_const (y := (0:V))).congr ?_
  filter_upwards [hx] with z hz
  simp only [hz,zero_smul]

theorem smooth_weight (x : Vector) (i : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ => g (x+t • Pi.single i 1) • kernel b C f (v (x+t • Pi.single i 1))) := by
  obtain ⟨j,hj⟩ := w.axis i
  have hc : ContDiff ℝ ∞ (fun t : ℝ => x+t • Pi.single i 1) := by fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases w.cases (x+t • Pi.single i 1) with ⟨_,_,hx⟩ | hx
  · have hu : v (x+t • Pi.single i 1) ∈ δ.region := he.trans_le hx
    have hk := h.smooth.contDiffAt (δ.region_open.mem_nhds hu)
    have hv : ContDiff ℝ ∞ (fun t : ℝ => v (x+t • Pi.single i 1)) := by
      simp_rw [hj x]
      fun_prop
    exact (w.smooth.comp hc).contDiffAt.smul (hk.comp t hv.contDiffAt)
  refine (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt.eventually hx] with s hs
  simp only [hs,zero_smul]

end Window
end UniqueCFT.Rigidity.Profile
end
