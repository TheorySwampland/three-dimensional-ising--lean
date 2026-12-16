module

public import UniqueCFT.Lattice.Inner.Saturation.Compact
import Mathlib.Analysis.Convex.Continuous

/-! One extraction for all lengths, including lengths chosen after
selecting a good physical radius. Monotonicity and continuity at positive
length extend the countable table without an exceptional set in length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter Real Selection
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {ν : CriticalState} {α a g : ℝ} {q : ℝ → ℝ → ℝ} {t : ℕ → ℝ}

private theorem extend_lengths {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hm : ∀ j, MonotoneOn (F j) (Ioi 0)) (hG : ContinuousOn G (Ioi 0))
    (ht : ∀ p : PositiveLength, Tendsto (fun j => F j (length p)) atTop (𝓝 (G (length p))))
    (ha : 0 < a) : Tendsto (fun j => F j a) atTop (𝓝 (G a)) := by
  have hc := (hG a ha).continuousAt (isOpen_Ioi.mem_nhds ha)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨u,v,h,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hc.eventually (lt_mem_nhds hy))
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (max_lt h.1 ha)
    have hp₀ := (le_max_right _ _).trans_lt hp
    let i : PositiveLength := ⟨p,by exact_mod_cast hp₀⟩
    have hpi : y < G (length i) :=
      h' (show (p:ℝ) ∈ Ioo u v from ⟨(le_max_left _ _).trans_lt hp,hp'.trans h.2⟩)
    filter_upwards [(ht i).eventually_const_lt hpi] with j hj
    exact hj.trans_le (hm j hp₀ ha hp'.le)
  · intro y hy
    obtain ⟨u,v,h,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hc.eventually (gt_mem_nhds hy))
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn h.2
    have hp₀ := ha.trans hp
    let i : PositiveLength := ⟨p,by exact_mod_cast hp₀⟩
    have hpi : G (length i) < y :=
      h' (show (p:ℝ) ∈ Ioo u v from ⟨h.1.trans hp,hp'⟩)
    filter_upwards [(ht i).eventually_lt_const hpi] with j hj
    exact (hm j ha hp₀ hp.le).trans_lt hj

/-- Simultaneous full arms at one radius. -/
structure AtRadius (ν : CriticalState) (t : ℕ → ℝ) (q : ℝ → ℝ → ℝ) (r : ℝ) : Prop where
  excess : ∀ a, 0 < a → Tendsto (fun j =>
    Sweep.excess (planeEntropy ν) (exp (t j)*r) (a*(exp (t j)*r))) atTop (𝓝 (armLimit q a))
  contact : ∀ a b, 0 < a → 0 < b → Tendsto (fun j =>
    Sweep.contact (planeEntropy ν) (exp (t j)*r) (b*(exp (t j)*r)) (a*(exp (t j)*r)))
      atTop (𝓝 (q a b))

theorem Restored.extract_radius (h : Restored ν α t q) (hα : 0 < α) (hq : ArmLaw q g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν (t ∘ φ) q r := by
  let F (p : PositiveLength) (j : ℕ) (s : ℝ) :=
    |fullArm ν (length p) (t j+s) - armLimit q (length p)|
  obtain ⟨φ,hφ,hs⟩ := extract (f := F) (μ := timeMeasure α)
    (fun p => .of_forall fun j => integrable_arm_error ν hα q _ (length_pos p))
    (fun _ _ _ => abs_nonneg _) (fun p => h.excess _ (length_pos p))
  refine ⟨φ,hφ,(timeMeasure.ae_exp_iff hα).mp ?_⟩
  filter_upwards [hs] with s hs
  have hu (a : ℝ) (ha : 0 < a) :
      Tendsto (fun j => fullArm ν a (t (φ j)+s)) atTop (𝓝 (armLimit q a)) := by
    apply extend_lengths (F := fun j b => fullArm ν b (t (φ j)+s)) _ _ _ ha
    · intro j u hu v hv huv
      have hm := (fullContact_law ν (t (φ j)+s)).limit_mono
        (le_of_lt hu) (le_of_lt hv) huv
      rwa [fullContact_limit ν _ hu,fullContact_limit ν _ hv] at hm
    · simpa only [interior_Ici] using hq.limit_concave.continuousOn_interior
    · intro p
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs,F] using hs p
  constructor
  · intro a ha
    simpa only [fullArm,exp_add,Function.comp_apply] using hu a ha
  · intro a b ha hb
    have ht : Tendsto (fun j => fullContact ν a b (t (φ j)+s)) atTop (𝓝 (q a b)) := by
      simp_rw [fullContact_defect ν ha hb,hq.defect ha.le hb.le]
      exact ((hu a ha).add (hu b hb)).sub (hu _ (add_pos ha hb))
    simpa only [fullContact,exp_add,Function.comp_apply] using ht

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
