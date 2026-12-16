module

public import UniqueCFT.Selection.Loop.Repair.Side
import Mathlib.Tactic.Linarith

/-! The actual lower contact is jointly measurable, including
arbitrary radii and the auxiliary angular cutoff. All original
samples retain their finite-mesh integrability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Filter Real UniqueCFT.Geometry Entropy Sweep Repair
open scoped Classical ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N R s β ψ φ T : X → ℝ}
    {S : Finset Site → ℝ} {M : ℝ}

def value (S : Finset Site → ℝ) (N R s a β : ℝ) :=
  lowerLoss S (FourArc.region (N*R) (N*s) a) N R s a β

theorem measurable_difference (S : Finset Site → ℝ) (hn : Measurable N)
    (hR : Measurable R) (hs : Measurable s) (hb : Measurable β)
    (hψ : Measurable ψ) (hφ : Measurable φ) (a : ℝ) :
    Measurable (fun x =>
      |readAt S (lowerSide (N x) (R x) (s x) (ψ x)) (N x*s x) (β x) (φ x) -
        readAt S (startSide (FourArc.region (N x*R x) (N x*s x) a)
          (N x) (R x) (s x) a) (N x*s x) (β x) (φ x)|) := by
  have hv := hn.mul hs
  have hz := (Shoulder.measurable_point hv hb
    (hv.mul ((measurable_const (a := (1:ℝ))).sub (measurable_cos.comp hφ)))).neg
  exact continuous_abs.measurable.comp
    ((TwoSided.measurable_pressure S (measurable_lower hn hR hs hψ) hz).sub
      (TwoSided.measurable_pressure S (measurable_start hn hR hs a) hz))

theorem observed (hm : SiteBound S M) (hn : Observed μ N) (hR : Observed μ R)
    (hs : Observed μ s) (hb : Observed μ β) (a : ℝ) :
    Observed μ (fun x => value S (N x) (R x) (s x) a (β x)) := by
  apply (hR.add hs).mul
  apply hb.half.mul
  apply Observed.angle
  simp only [mismatch,sq]
  apply (((hn.mul hn).mul hs).left sectorLaw).mul
  apply (hb.half.left sectorLaw).window
  · exact measurable_difference S (hn.measurable.comp measurable_fst.fst)
      (hR.measurable.comp measurable_fst.fst) (hs.measurable.comp measurable_fst.fst)
      (hb.measurable.comp measurable_fst.fst) measurable_fst.snd measurable_snd a
  have hp : 0 ≤ M := (abs_nonneg _).trans (hm 0 ∅)
  refine ⟨M+M,add_nonneg hp hp,.of_forall fun x φ => ?_⟩
  rw [abs_abs]
  exact (abs_sub _ _).trans (add_le_add (TwoSided.pressure_bound hm _ _)
    (TwoSided.pressure_bound hm _ _))

theorem value_nonneg (S : Finset Site → ℝ) (N a : ℝ) {R s β : ℝ}
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hb : 0 ≤ β) : 0 ≤ value S N R s a β := by
  apply mul_nonneg (add_nonneg hR hs)
  apply mul_nonneg (div_nonneg hb zero_le_two)
  rw [Geometry.angleAverage,intervalIntegral.integral_of_le
    (by linarith only [angleWidth_pos] : 3*angleWidth ≤ 4*angleWidth)]
  exact mul_nonneg (inv_nonneg.mpr angleWidth_pos.le)
    (integral_nonneg fun _ => mismatch_nonneg _ _ _ _ hs _)

private theorem zero_observed {f : X → ℝ} (h : Measurable f) : Observed 0 f :=
  ⟨h,0,by simp⟩

theorem measurable_charge (hm : SiteBound S M) (N a : ℝ) {x : X → ℝ}
    (hb : Measurable β) (hx : Measurable x) (hs : Measurable s) :
    Measurable (fun p => charge S N a (β p) (x p) (s p)) := by
  have h := observed hm (Observed.const 0 N) (zero_observed (hx.sub (hs.const_mul 2)))
    (zero_observed hs) (zero_observed hb) a
  exact Measurable.ite ((hx.prodMk hs) measurable_window)
    h.measurable.ennreal_ofReal measurable_const

theorem measurable_slice (hm : SiteBound S M) (N a : ℝ)
    (hb : Measurable β) (hT : Measurable T) :
    Measurable (fun p => slice S N a (β p) (T p)) := by
  let G (z : X × ℝ) := charge S N a (β z.1)
    (RepairRadius.outer (1-cos (3*β z.1)) (T z.1-z.2) z.2) (RepairRadius.small z.2)
  let U := {z : X × ℝ | z.2 ∈ Icc (2:ℝ) 4 ∧ T z.1-z.2 ∈ Icc 2 4}
  have hG : Measurable G := by
    apply measurable_charge hm N a (hb.comp measurable_fst) _
      (RepairRadius.measurable_small.comp measurable_snd)
    unfold RepairRadius.outer
    fun_prop
  have hU : MeasurableSet U := (measurable_snd measurableSet_Icc).inter
    (((hT.comp measurable_fst).sub measurable_snd) measurableSet_Icc)
  have he : (fun p => slice S N a (β p) (T p)) = fun p => ∫⁻ r, U.indicator G (p,r) := by
    funext p
    have hs : MeasurableSet (Icc (2:ℝ) 4 ∩ {r | T p-r ∈ Icc 2 4}) :=
      measurableSet_Icc.inter ((measurable_const.sub measurable_id') measurableSet_Icc)
    rw [slice,← lintegral_indicator hs]
    refine lintegral_congr (fun r => ?_)
    simp only [indicator,G,U,mem_inter_iff,mem_ofPred_eq]
  rw [he]
  exact (hG.indicator hU).lintegral_prod_right'

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe P Ω)
    (h : LoopData P S M) (a : RepairAperture P) (t : ℕ → ℝ) (ij : ℕ × ℕ)

theorem price_eq (z : AngularProbe.Sample Ω) :
    Q.lowerPrice h a t ij z = value S (exp (t ij.2)) (AngularProbe.innerRadius (t ij.2) z)
      (AngularProbe.capRadius (t ij.2) z) (a.angle ij.1) (Q.cutoff ij z) := by
  simp only [AngularProbe.lowerPrice,AngularProbe.patch,(patch_chart _ _ _).body_eq]
  rfl

theorem price_observed : Observed (Q.law t ij) (Q.lowerPrice h a t ij) := by
  obtain ⟨hR,hs⟩ := Q.radii t ij
  exact (observed h.entropy.site (Observed.const _ (exp (t ij.2))) hR hs
    (Q.observed_cutoff t ij) (a.angle ij.1)).congr (fun z => (price_eq Q h a t ij z).symm)

theorem price_nonneg (z : AngularProbe.Sample Ω) : 0 ≤ Q.lowerPrice h a t ij z := by
  rw [price_eq]
  exact value_nonneg _ _ _ (AngularProbe.inner_pos _ _).le (AngularProbe.cap_pos _ _).le
    (Q.cutoff_bound _ _).1.le

end UniqueCFT.Selection.Loop.Lower
end
