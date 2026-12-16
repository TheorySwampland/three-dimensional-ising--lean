module

public import UniqueCFT.Lattice.FiniteArm.Unit
public import UniqueCFT.Lattice.FiniteArm.Envelope
public import UniqueCFT.Selection.FiniteArm.Representative

/-!
# Growth of the spatial arm along bounded magnetic realizations

The uniform input is the polygon estimate on the original lattice.
Straight-net gluing and interior trials at almost every radius suffice
for the contact identity. No limiting short-arm bound is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real TopologicalSpace
open UniqueCFT.Entropy UniqueCFT.Entropy.FiniteArm Sweep
open QFTModel.Ising3D ContactTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {ν : CriticalState} {α γ p B D : ℝ} {t : ℕ → ℝ}

theorem netArm.nonneg (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r u : ℝ) :
    0 ≤ netArm Ω M r u := by
  apply Real.sSup_nonneg
  rintro _ ⟨v,_,rfl⟩
  exact netContact_nonneg _ _ _ _ _

/-- The smoothed upper growth estimate for one limiting net. -/
theorem PolygonMean.growth_of_same {F : ℝ → ℝ → ℝ} (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (hB : 0 ≤ B) (hD : 0 ≤ D) (hΩ : ‖Ω‖ = 1)
    (ht : Tendsto t atTop atTop) (hb : ∀ j, baseReading ν α p (t j) ≤ D)
    (hd : ∀ᵐ s, Law (netContact Ω M (exp s)))
    (hp : ∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s))
    (heq : SameArms (netArm Ω M) F) (hf₀ : ∀ s u, 0 < u → 0 ≤ F (exp s) u)
    (hm : Measurable (Function.uncurry (relativeArm F))) :
    Growth α γ (B*(1+D)) F := by
  refine ⟨hα,hm,hf₀,heq.slope (hd.mono
    (fun _ hs => hs.ratio_antitone)),?_⟩
  intro v hv
  have hv' := hv.1
  let f (s : ℝ) := secant (F (exp s)) (exp s) v
  let g (j : ℕ) (s : ℝ) := latticeSecant ν v (t j+s)
  have hf : Measurable f :=
    (hm.comp (measurable_const.prodMk measurable_id)).div_const _
  have hn (s : ℝ) : 0 ≤ f s := div_nonneg (hf₀ s _ (mul_pos hv' (exp_pos _))) hv'.le
  have hi (j) : Integrable (g j) (timeMeasure α) :=
    (timeMeasure.integrable_iff hα _).mpr (latticeSecant.weighted ν hα hv' _)
  have hg (j) : 0 ≤ᵐ[timeMeasure α] g j :=
    Eventually.of_forall fun _ => (latticeSecant.bounds ν hv' _).1
  have hu (j) : (∫ s, g j s ∂timeMeasure α) ≤ B * v ^ (-γ) * (1+D) := by
    rw [show (∫ s, g j s ∂timeMeasure α) = armReading ν α v (t j) from
      timeMeasure.smooth hα (latticeSecant ν v) (t j)]
    exact (h _ ⟨hv',hv.2.le⟩ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hb j) _) (by positivity))
  have hl : ∀ᵐ s, ∀ z < f s, ∀ᶠ j in atTop, z < g j s := by
    filter_upwards [heq,netArm.lower ν hΩ ht hd hp hv'] with s he hs
    simpa only [f,g,secant,he _ (mul_pos hv' (exp_pos s))] using hs
  have hs := meanBound_of_tests hα hf hn hi hg hl (by positivity) hu
  have he : (fun s => v * f s) = relativeArm F v := by
    funext s
    exact mul_div_cancel₀ _ hv'.ne'
  have he' : v * (B * v ^ (-γ) * (1+D)) = B * (1+D) * v ^ (1-γ) := by
    rw [sub_eq_add_neg,Real.rpow_add hv', Real.rpow_one]
    ring
  simpa only [he,he'] using hs.scale hv'.le

/-- The smoothed upper growth estimate for one limiting net. -/
theorem PolygonMean.growth (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (hB : 0 ≤ B) (hD : 0 ≤ D) (hΩ : ‖Ω‖ = 1)
    (ht : Tendsto t atTop atTop) (hb : ∀ j, baseReading ν α p (t j) ≤ D)
    (hd : ∀ᵐ s, Law (netContact Ω M (exp s)))
    (hp : ∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s))
    (hm : Measurable (Function.uncurry (relativeArm (netArm Ω M)))) :
    Growth α γ (B*(1+D)) (netArm Ω M) :=
  h.growth_of_same hα hB hD hΩ ht hb hd hp
    (Eventually.of_forall fun _ _ _ => rfl) (fun _ _ _ => netArm.nonneg _ _ _ _) hm

theorem PolygonMean.law [SeparableSpace H] (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (hB : 0 ≤ B) (hΩ : ‖Ω‖ = 1) (ht : Tendsto t atTop atTop)
    (hb : ∀ j, baseReading ν α p (t j) ≤ D)
    (hn : ∀ᵐ s, StraightNet Ω M (exp s))
    (hp : ∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s)) :
    ∀ᵐ s, Law (netContact Ω M (exp s)) := by
  refine ae_law_of_unit (ν := ν) (B := B * (1+D)) hΩ hα ht hn hp ?_
  intro j
  have hu := h 1 ⟨zero_lt_one,le_rfl⟩ (t j)
  rw [Real.one_rpow,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hb j) _) hB)

end UniqueCFT.Selection.FiniteArm
end
