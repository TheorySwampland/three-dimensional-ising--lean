module

public import UniqueCFT.Entropy.Repair.Join.WindowPayment
public import UniqueCFT.Lattice.Loop.WindowCap
public import UniqueCFT.Lattice.Loop.ArmBudget

/-! The middle-band cost of the two synthetic reference contacts.
The disk slice is tested in the two physical radius labels. The
isolated term and the missing shoulder are the existing wedge and
tail estimates for those same labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Filter Set Real MeasureTheory QFTModel.Ising3D UniqueCFT.Geometry Entropy Entropy.Sweep
open Entropy.Repair.Join Loop FiniteArm

variable {ν : CriticalState} {P : AngularProfile} {C A q c : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {t : ℕ → ℝ} {T k : ℕ → ℕ}

private theorem window_scaled {f : ℕ × ℕ → Sample Ω → ℝ}
    (hf : TestedNull iteratedTail (Q.law t) f) (d : ℝ) :
    TestedNull iteratedTail (Q.law t) (fun ij z => d * f ij z) := by
  refine ⟨hf.finite.mono fun _ hi => hi.const_mul d, ?_⟩
  have ht := Tendsto.const_mul d hf.small
  simpa only [TestedError,integral_const_mul,mul_zero] using ht

theorem referenceCost_small (h : LoopData P (planeEntropy ν) (log 2))
    (hl : Q.localRadii) (hs : Q.innerSupport) (ha : ArmBudget ν P C)
    (hr : RetainedLimit ν P C t)
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i))) :
    VanishingMajorant iteratedTail (Q.law t) (fun ij z =>
      referenceCost (planeEntropy ν) (exp (t ij.2))
        (capRadius (t ij.2) z) (innerRadius (t ij.2) z) (Q.cutoff ij z)) ∧
    VanishingMajorant iteratedTail (Q.law t) (fun ij z =>
      referenceCost (planeEntropy ν) (exp (t ij.2))
        (innerRadius (t ij.2) z) (capRadius (t ij.2) z) (Q.cutoff ij z)) := by
  let R : ℕ × ℕ → Sample Ω → ℝ := fun ij => innerRadius (t ij.2)
  let r : ℕ × ℕ → Sample Ω → ℝ := fun ij => capRadius (t ij.2)
  have hR : ∀ ij, Measurable (R ij) := fun ij => (Q.radii t ij).1.measurable
  have hr' : ∀ ij, Measurable (r ij) := fun ij => (Q.radii t ij).2.measurable
  have hD : ∀ ij, Measurable (fun z => R ij z + r ij z) := fun ij => (hR ij).add (hr' ij)
  have hp : ∀ ij z, 0 < R ij z := fun _ _ => inner_pos _ _
  have hq : ∀ ij z, 0 < r ij z := fun _ _ => cap_pos _ _
  have hd := fun ij z => add_pos (hp ij z) (hq ij z)
  have hx : ∀ ij, ∀ᵐ z ∂Q.law t ij, exp (t ij.2) * R ij z = exp (z.1.2 + z.1.1.2) :=
    fun _ => Eventually.of_forall fun _ => scaled_inner _ _
  have hy : ∀ ij, ∀ᵐ z ∂Q.law t ij, exp (t ij.2) * r ij z =
      exp (z.1.2 + (innerLabels z.1.1).2) := by
    intro ij
    have hh : ∀ᵐ z ∂Q.law t ij,
        LoopRange ((logRadii z.1).1 - t ij.2, (logRadii z.1).2 - t ij.2) :=
      Measure.quasiMeasurePreserving_fst.ae (hl (t ij.2))
    filter_upwards [hh] with z hz
    rw [exp_add]
    exact (relabeled_radii (z := z) hz).2.symm
  have hm : Measurable (Function.uncurry (referenceSlice (planeEntropy ν))) :=
    measurable_referenceSlice h.entropy measurable_fst measurable_snd
  have ht := hr.referenceSlice Q
  have ha₁ := ht.transfer hm measurable_innerLabels.snd (hs.mono fun _ hz => hz.2.2)
    (fun ij => (hr' ij).const_mul (exp (t ij.2))) hy (fun ij => (hD ij).div (hr' ij))
    (by
      intro ij z
      rw [Pi.div_apply,abs_of_nonneg (div_nonneg (hd ij z).le (hq ij z).le),
        div_le_iff₀ (hq ij z)]
      have hu : R ij z ≤ 2 * r ij z := cap_large _ _
      linarith only [hu,hq ij z])
  have ha₂ := ht.transfer hm measurable_snd (hs.mono fun _ hz => hz.2.1)
    (fun ij => (hR ij).const_mul (exp (t ij.2))) hx (fun ij => (hD ij).div (hR ij))
    (by
      intro ij z
      rw [Pi.div_apply,abs_of_nonneg (div_nonneg (hd ij z).le (hp ij z).le),
        div_le_iff₀ (hp ij z)]
      have hu : r ij z ≤ 2 * R ij z := cap_small _ _
      linarith only [hu,hp ij z])
  obtain ⟨hw₁,hw₂,_⟩ := (ha.wing hr Q).all h hl hs
  obtain ⟨hc₁,hc₂,_⟩ := he.tail_cost hw hl hs h (planeWorkCover h)
  refine ⟨⟨_,(window_scaled (hw₁.wedge.add ha₁) 8).add (window_scaled hc₁ 16),?_⟩,
    ⟨_,(window_scaled (hw₂.wedge.add ha₂) 8).add (window_scaled hc₂ 16),?_⟩⟩
  · exact Eventually.of_forall fun ij => Eventually.of_forall fun z =>
      referenceCost_le h.entropy h.flip (planeExteriorDecay ν) (exp_pos (t ij.2))
        (hq ij z) (R ij z) (Q.cutoff_mem ij z).1 ((Q.cutoff_mem ij z).2.trans_lt h.balance.angle)
        (hd ij z).le (add_comm _ _)
  exact Eventually.of_forall fun ij => Eventually.of_forall fun z =>
    referenceCost_le h.entropy h.flip (planeExteriorDecay ν) (exp_pos (t ij.2))
      (hp ij z) (r ij z) (Q.cutoff_mem ij z).1 ((Q.cutoff_mem ij z).2.trans_lt h.balance.angle)
      (hd ij z).le rfl

end UniqueCFT.Selection.AngularProbe
end
