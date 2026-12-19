module

public import StressTensor.IsingIII.RealTime.Glue.Main
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The two imaginary-axis limits with a moving heat parameter.
The compact support lies inside one cylinder of joint continuity.
Only the value on that support contributes to the smeared limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Glue

open Set Metric Filter MeasureTheory Complex
open scoped Topology ComplexConjugate

variable {r K : ℝ} {F : ℂ → ℂ → ℂ} {G : ℂ × ℂ → ℂ} {χ : ℝ → ℝ}

def axis (K t : ℝ) : ℂ × ℂ := (t * I, (K : ℂ) - t * I)

def right (K : ℝ) (p : ℝ × ℝ) : ℂ × ℂ :=
  ((p.1 : ℂ) + p.2 * I, (K : ℂ) - p.2 * I)

def left (K : ℝ) (p : ℝ × ℝ) : ℂ × ℂ :=
  (((-p.1 : ℝ) : ℂ) + p.2 * I, (K : ℂ) - (((-p.1 : ℝ) : ℂ) + p.2 * I))

theorem cylinder_open (r : ℝ) : IsOpen {q : ℂ × ℂ | ‖q.1‖ < r ∧ r < q.2.re} :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_re.comp continuous_snd))

theorem axis_mem {t : ℝ} (ht : |t| < r) (hK : r < K) :
    ‖(axis K t).1‖ < r ∧ r < (axis K t).2.re := by
  simpa only [axis, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, sub_re,
    ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero]
      using And.intro ht hK

variable (hG : ContinuousOn G {q | ‖q.1‖ < r ∧ r < q.2.re})
    (hF : ∀ z k : ℂ, ‖z‖ < r → z.re ≠ 0 → r < k.re → G (z,k) = F z k)
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : ∀ t ∈ tsupport χ, |t| < r) (hK : r < K)

include hG hF hχ hc hs hK

/-- A continuous approach to the same axis gives uniform convergence on
the supporting compact set, and convergence of the full real integral. -/
theorem path_limit (P : ℝ × ℝ → ℂ × ℂ) (hp : Continuous P)
    (h₀ : ∀ t : ℝ, P (0,t) = axis K t)
    (hn : ∀ s : ℝ, 0 < s → ∀ t : ℝ, (P (s,t)).1.re ≠ 0) :
    TendstoUniformlyOn (fun s t : ℝ => F (P (s,t)).1 (P (s,t)).2)
      (fun t => G (axis K t)) (𝓝[>] 0) (tsupport χ) ∧
    Tendsto (fun s : ℝ => ∫ t, χ t • F (P (s,t)).1 (P (s,t)).2) (𝓝[>] 0)
      (𝓝 (∫ t, χ t • G (axis K t))) := by
  let S := {q : ℂ × ℂ | ‖q.1‖ < r ∧ r < q.2.re}
  have hm : {(0 : ℝ)} ×ˢ tsupport χ ⊆ P ⁻¹' S := by
    rintro ⟨s,t⟩ ⟨hs',ht⟩
    change s = 0 at hs'
    change P (s,t) ∈ S
    rw [hs',h₀]
    exact axis_mem (hs _ ht) hK
  obtain ⟨u,v,hu,_,hu₀,hv,huv⟩ := generalized_tube_lemma isCompact_singleton
    hc.isCompact ((cylinder_open r).preimage hp) hm
  have h0 : (0 : ℝ) ∈ u := hu₀ rfl
  have hmem : ∀ s ∈ u, ∀ t ∈ tsupport χ, P (s,t) ∈ S :=
    fun _ hsu _ ht => huv ⟨hsu,hv ht⟩
  have heq : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t ∈ tsupport χ,
      G (P (s,t)) = F (P (s,t)).1 (P (s,t)).2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds h0)]
      with s (hsp : 0 < s) hsu
    intro t ht
    have hm' := hmem s hsu t ht
    exact hF _ _ hm'.1 (hn s hsp t) hm'.2
  have hcg {p : ℝ × ℝ} (hu' : p.1 ∈ u) (ht : p.2 ∈ tsupport χ) :
      ContinuousAt (G ∘ P) p :=
    (hG.continuousAt ((cylinder_open r).mem_nhds (hmem _ hu' _ ht))).comp hp.continuousAt
  constructor
  · refine TendstoUniformlyOn.congr (F := fun s t : ℝ => G (P (s,t))) ?_ heq
    have hcg' : ContinuousOn (fun p : ℝ × ℝ => G (P p)) (u ×ˢ tsupport χ) :=
      fun _ h => (hcg h.1 h.2).continuousWithinAt
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨w,hw,hw'⟩ := hc.isCompact.mem_uniformity_of_prod
      (f := fun s t => G (P (s,t))) hcg' h0 (Metric.dist_mem_uniformity hε)
    rw [nhdsWithin_eq_nhds.mpr (hu.mem_nhds h0)] at hw
    filter_upwards [mem_nhdsWithin_of_mem_nhds hw] with s hsw
    intro t ht
    rw [← h₀, dist_comm]
    exact hw' s hsw t ht
  let H (s t : ℝ) := χ t • G (P (s,t))
  have hz (s t : ℝ) (ht : t ∉ tsupport χ) : H s t = 0 := by
    have h := (notMem_tsupport_iff_eventuallyEq.mp ht).eq_of_nhds
    exact (congrArg (fun c : ℝ => c • G (P (s,t))) h).trans (zero_smul ℝ _)
  have hH : ContinuousOn H.uncurry (u ×ˢ univ) := by
    intro p hp'
    by_cases ht : p.2 ∈ tsupport χ
    · exact (((hχ.comp continuous_snd).continuousAt).smul (hcg hp'.1 ht)).continuousWithinAt
    have hzero : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℂ)) p := continuousAt_const
    refine ContinuousAt.continuousWithinAt (hzero.congr_of_eventuallyEq ?_)
    have he := (isClosed_tsupport χ).isOpen_compl.mem_nhds ht
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds he] with q hq
    exact hz _ _ hq
  have ht := (continuousOn_integral_of_compact_support (μ := volume)
    (f := H) hc.isCompact hH (fun s t _ => hz s t)).continuousAt (hu.mem_nhds h0)
  have hbase : (∫ t, H 0 t) = ∫ t, χ t • G (axis K t) := by simp only [H,h₀]
  rw [← hbase]
  refine (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr' ?_
  filter_upwards [heq] with s hse
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases h : χ t = 0
  · simp only [H,h,zero_smul]
  simp only [H,hse t (subset_tsupport χ h)]

theorem right_limit :
    Tendsto (fun s : ℝ => ∫ t : ℝ, χ t • F ((s : ℂ) + t * I) ((K : ℂ) - t * I))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, χ t • G (t * I, (K : ℂ) - t * I))) := by
  refine (path_limit hG hF hχ hc hs hK (right K) ?_ ?_ ?_).2
  · unfold right
    fun_prop
  · intro t
    simp [right,axis]
  · intro s hsp t
    simp [right,hsp.ne']

theorem left_limit :
    Tendsto (fun s : ℝ => ∫ t : ℝ, χ t • F (((-s : ℝ) : ℂ) + t * I)
      ((K : ℂ) - (((-s : ℝ) : ℂ) + t * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, χ t • G (t * I, (K : ℂ) - t * I))) := by
  refine (path_limit hG hF hχ hc hs hK (left K) ?_ ?_ ?_).2
  · unfold left
    fun_prop
  · intro t
    simp [left,axis]
  · intro s hsp t
    simp [left,hsp.ne']

end StressTensor.IsingIII.RealTime.Glue
end
