module

public import UniqueCFT.Conformal.Transfer.Bilateral.Estimate
public import UniqueCFT.Lattice.Strip.Window.Single.LocalWeak

/-! The reflected prediction errors vanish, and the fully coupled
matrix element has the correct strong limit. Thus the same local
witness works simultaneously for every pair of exterior probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Filter Metric Entropy Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer (planeFunction reflectSpin reflectedError TwoSided farAbove proxyBall)
open UniqueCFT.Transfer.Disk (inside outside)
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} {z : ℂ} {h C K : ℝ}
    {hs : ∀ n, S n ⊆ V n} {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    {x : Single.Plane μ →L[ℝ] Single.Plane μ}

theorem prediction (hV : Germ.Exhausts a V) (F : Probe (farAbove z h)) :
    ∃ f : ∀ n, Pattern (V n) → ℝ, (∀ n u, |f n u| ≤ 1) ∧
      Tendsto (fun n => Single.observe r n (V n) (f n)) atTop
        (𝓝 (Single.embed μ (plane μ (F.value μ)))) ∧
      Tendsto (fun n => reflectedError ν (F.row (ν := ν) (p := p) (a := a) n)
        (planeFunction (f n))) atTop (𝓝 0) := by
  obtain ⟨f,hf,he⟩ := Single.exists_bounded_observation r hV _ (plane_bound (F.value_bound μ))
  have hm := Kosaki.lpMeas_mono μ.toMeasure (localField_mono
    (show farAbove z h ⊆ positiveTime from fun _ hx => hx.1)) (F.value_mem μ)
  exact ⟨f,hf,he,Single.reflected_error r (F.row_samples r) (F.reflected_samples r) hm he⟩

theorem estimate_limit (hh : 0 < h) {hV : Germ.Exhausts a V}
    (hX : Single.Approximates r hs hV X x)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {W : ℕ → SpinConfiguration → ℝ}
    (H : ∀ j, Estimate ν (hs (m j)) (X (m j)) (outside a z h (m j)) K (error j) (W j))
    (F G : Probe (farAbove z h)) :
    Tendsto (fun j => ∫ σ, W j σ * (F.row (ν := ν) (p := p) (a := a ∘ m) j σ *
      G.row (ν := ν) (p := p) (a := a ∘ m) j (reflectSpin σ)) ∂ν.val.toMeasure)
      atTop (𝓝 ⟪plane μ (F.value μ), x (plane μ (G.value μ))⟫) := by
  obtain ⟨f,hf,tf,ef⟩ := prediction r hV F
  obtain ⟨g,hg,tg,eg⟩ := prediction r hV G
  have ht := (Single.pairing_limit r hs hV hX tf tg).comp hm
  have he := (((ef.add eg).comp hm).const_mul K).add error_tendsto
  rw [add_zero,add_zero,mul_zero] at he
  have hh' := he.add (tendsto_iff_dist_tendsto_zero.mp ht)
  rw [zero_add] at hh'
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh'
  filter_upwards [probe_local r hh hm F,probe_local r hh hm G] with j hf' hg'
  obtain ⟨T,ht',lf⟩ := hf'
  obtain ⟨U,hu,lg⟩ := hg'
  have hp := H j T U ht' hu _ _ lf lg (fun _ => F.unit _) (fun _ => G.unit _)
    (f (m j)) (g (m j)) (hf _) (hg _)
  refine (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  rw [Real.dist_eq]
  simp only [Function.comp_apply]
  simp_rw [← mul_assoc (W j _),mul_comm (W j _) (F.row (ν := ν) (p := p) (a := a ∘ m) j _)]
  exact hp

end UniqueCFT.StripWindow.Interior.Bilateral
end
