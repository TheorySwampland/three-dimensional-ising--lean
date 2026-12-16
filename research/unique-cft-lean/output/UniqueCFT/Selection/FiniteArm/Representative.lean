module

public import UniqueCFT.Selection.FiniteArm.Local
public import UniqueCFT.Selection.Kernel.Radius

/-!
# Replacing a straight-arm family on exceptional radii

An exceptional set of radii does not change an integrated annulus term
even at one prescribed time. In particular the budget used inside each
geometric pulse table is independent of the representative.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Entropy.FiniteArm

def SameArms (F G : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ s : ℝ, ∀ u, 0 < u → F (exp s) u = G (exp s) u

variable {F G : ℝ → ℝ → ℝ} {α a b : ℝ}

theorem SameArms.symm (h : SameArms F G) : SameArms G F :=
  h.mono fun _ hs u hu => (hs u hu).symm

theorem SameArms.slope (h : SameArms F G)
    (hs : ∀ᵐ s : ℝ, AntitoneOn (fun t => F (exp s) t / t) (Ioi 0)) :
    ∀ᵐ s : ℝ, AntitoneOn (fun t => G (exp s) t / t) (Ioi 0) := by
  filter_upwards [h,hs] with s he hl u hu v hv huv
  dsimp only
  rw [← he _ hu,← he _ hv]
  exact hl hu hv huv

theorem SameArms.arms (h : SameArms F G) (ha : Arms α F) : Arms α G := by
  refine ⟨?_,h.slope ha.slope,?_⟩
  · filter_upwards [h,ha.nonneg] with s he hp u hu
    exact (hp u hu).trans_eq (he u hu)
  · intro v hv
    apply (ha.integrable v hv).congr
    filter_upwards [h] with s he
    simp only [secant,he _ (mul_pos hv (exp_pos s))]

theorem SameArms.localTerm (h : SameArms F G) (ha : 0 < a) (hab : a ≤ b) (j : ℕ) (s : ℝ) :
    FiniteArm.localTerm F a b j s = FiniteArm.localTerm G a b j s := by
  let c := log ((4:ℝ)^j) + s
  have hh := (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae h
  have hu := log_quasiMeasurePreserving.ae hh
  have hb := ha.trans_le hab
  rw [FiniteArm.localTerm, FiniteArm.localTerm, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show Ioc a b ⊆ Ioi 0 from fun _ hx => ha.trans hx.1) hu,
    ae_restrict_mem measurableSet_Ioc] with x hx hx'
  have hx₀ := ha.trans hx'.1
  have he : exp (log x + c) = (4:ℝ)^j*x*exp s := by
    rw [exp_add, exp_log hx₀,show c = _ from rfl, exp_add,exp_log (by positivity)]
    ring
  exact (he ▸ hx (b*2^j*exp s) (by positivity))

theorem SameArms.localCost (h : SameArms F G) (ha : 0 < a) (hab : a ≤ b) :
    FiniteArm.localCost F a b = FiniteArm.localCost G a b := by
  funext s
  exact congrArg (1 + ·) (tsum_congr (fun j => h.localTerm ha hab j s))

end UniqueCFT.Selection.FiniteArm
end
