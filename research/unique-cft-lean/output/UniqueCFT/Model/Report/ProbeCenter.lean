module

public import UniqueCFT.Model.Report.ProbeLocal
public import UniqueCFT.Lattice.Report.Gauge.Pairing
public import UniqueCFT.Lattice.Report.Restart.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual even-bit mean at the origin is a microscopic reading
in the small core. Only the fine cells hit by the test enter this
mean, regardless of the other coordinates of the same report. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Probe

open Filter MeasureTheory Mixing QFTModel.Ising3D
open Response.Block (Index U weight entries site_close)
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s D n : ℕ} {f : RealTest} {α β ρ : ℝ} {W : Allowed P s} {hn : 0 < n}
    {Y Z : Allowed P (s*n)} (M : Restart.EvenMarker P f)

def central (Y : Allowed P D) : Gauge.Reading :=
  fun σ => ((Y.copies 0).kernel σ).mean (fun b => if M.tag b then 1 else 0)

theorem central_unit (Y : Allowed P D) (σ : SpinConfiguration) :
    0 < central M Y σ ∧ central M Y σ ≤ 1 := by
  have ht : ∃ b, M.tag b = true := by
    by_contra! h
    have he := M.value Y.slot 0
    simp [h] at he
    linarith only [he,(Restart.gauge_range 0).1]
  obtain ⟨b,hb⟩ := ht
  unfold central
  refine ⟨?_,Law.mean_le _ (fun _ => by split <;> norm_num)⟩
  unfold Law.mean
  refine Finset.sum_pos' (fun i _ => mul_nonneg (Law.positive _ _).le
    (by dsimp; split <;> norm_num)) ⟨b,Finset.mem_univ _,?_⟩
  simpa only [hb,ite_true,mul_one] using ((Y.copies 0).kernel σ).positive b

theorem central_eq (h : W.Follows Y hn (α * W.referenceGain n)) (σ : SpinConfiguration) :
    central M Y σ = ((entries W.copies n).kernel σ).mean
      (fun y => Restart.gauge ((α*W.referenceGain n)*U n f P.menu.mark y)) := by
  rw [central,Restart.follows_kernel h,Formula.effective,Law.bind_mean]
  exact congrArg ((entries W.copies n).kernel σ).mean (funext (M.block Y.slot _))

theorem integral_central (h : W.Follows Y hn (α * W.referenceGain n)) :
    (∫ σ, central M Y σ ∂ν.val.toMeasure) = response W n f α := by
  rw [response,Instrument.law_mean]
  exact integral_congr_ae (.of_forall (central_eq M h))

theorem central_diff (h : W.Follows Y hn (α * W.referenceGain n))
    (h' : W.Follows Z hn (β * W.referenceGain n))
    (ha : α ∈ Set.Icc (1/2:ℝ) 2) (hb : β ∈ Set.Icc (1/2:ℝ) 2)
    (σ : SpinConfiguration) :
    |central M Y σ - central M Z σ| ≤ 4*|α-β| := by
  rw [central_eq M h,central_eq M h',← Law.mean_sub]
  apply Law.abs_mean_bound
  intro x
  rw [mul_assoc,mul_assoc]
  exact Restart.gauge_change _ ha hb

theorem clearance (hc : HasCompactSupport ⇑f) (hf : tsupport ⇑f ⊆ Metric.ball 0 ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Site, weight n f i ≠ 0 →
      ‖latticePoint (n : ℝ)⁻¹ i‖ + 1 / (2*n : ℝ) ≤ ρ := by
  by_cases h : (tsupport ⇑f).Nonempty
  · obtain ⟨x,hx,hmax⟩ := hc.isCompact.exists_isMaxOn h continuous_norm.continuousOn
    have hx' : ‖x‖ < ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hf hx
    have ht : Tendsto (fun n : ℕ => (1:ℝ)/(2*n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
    filter_upwards [ht.eventually_le_const (sub_pos.mpr hx')] with n hn i hi
    exact (add_le_add (hmax (subset_tsupport _ hi)) hn).trans_eq (by ring)
  · exact .of_forall fun n i hi => (h ⟨latticePoint (n:ℝ)⁻¹ i,subset_tsupport _ hi⟩).elim

theorem central_inner (hr : 0 < ρ) (hc : HasCompactSupport ⇑f)
    (hf : tsupport ⇑f ⊆ Metric.ball 0 ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W : Allowed P s} {hn : 0 < n}
      {Y : Allowed P (s*n)} {α : ℝ}, W.Follows Y hn (α*W.referenceGain n) →
      SpinLocal (Gauge.inner (s*n) 0 ρ) (central M Y) := by
  filter_upwards [clearance hc hf] with n hd
  intro s W hn Y α h
  let S : Finset (Index n) := Finset.univ.filter (fun i => weight n f i.val ≠ 0)
  let g := fun y => Restart.gauge ((α*W.referenceGain n)*U n f P.menu.mark y)
  have hg : Reads S g := by
    intro x y he
    apply congrArg Restart.gauge
    unfold U
    refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_))
    by_cases hi : weight n f i.val = 0
    · rw [hi,zero_mul,zero_mul]
    · rw [he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)]
  rw [show central M Y = fun σ => ((entries W.copies n).kernel σ).mean g from
    funext (central_eq M h),Gauge.inner,smul_zero,ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate_zero]
  apply (Instrument.array_local (fun i : Index n => W.copies i.val) hg).mono
  intro x hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  have hs := W.pos
  have he := hd i.val (Finset.mem_filter.mp hi).2
  rw [Annulus.mem_core_iff (by positivity) hr]
  have ht := dist_triangle (latticePoint ((s*n:ℕ):ℝ)⁻¹ x) (latticePoint (n:ℝ)⁻¹ i.val) 0
  rw [dist_zero_right,dist_zero_right] at ht
  exact ht.trans ((add_le_add_left (site_close hs hn (W.copies_sites _ hx)) _).trans
    (by rwa [add_comm]))

end UniqueCFT.Report.Probe
end
