module

public import UniqueCFT.Analysis.Rigidity.Newton.Puiseux
public import Mathlib.Basic.Sign.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Lift a finite system of signs along an analytic base arc. A
single power substitution lists every possible real root. One of
the finitely many branches realizes the required signs frequently,
hence throughout a right neighborhood of zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Filter Set
open scoped Topology

theorem sign_stable {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ k : SignType, ∀ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (f t) = k := by
  by_cases he : ∀ᶠ t in 𝓝 (0:ℝ), f t = 0
  · exact ⟨0,(he.filter_mono nhdsWithin_le_nhds).mono fun _ ht => sign_eq_zero_iff.mpr ht⟩
  obtain ⟨n,g,hg,h₀,hh⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr he
  rcases lt_or_gt_of_ne h₀ with h|h
  · refine ⟨-1,?_⟩
    have hs := hg.continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [(hh.and hs).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t ht hp
    rw [ht.1,sub_zero,smul_eq_mul]
    exact sign_neg (mul_neg_of_pos_of_neg (pow_pos (show 0 < t from hp) _) ht.2)
  refine ⟨1,?_⟩
  have hs := hg.continuousAt.eventually (lt_mem_nhds h)
  filter_upwards [(hh.and hs).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  rw [ht.1,sub_zero,smul_eq_mul]
  exact sign_pos (mul_pos (pow_pos (show 0 < t from hp) _) ht.2)

theorem sign_frequent {f : ℝ → ℝ} {k : SignType} (hf : AnalyticAt ℝ f 0)
    (h : ∃ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (f t) = k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (f t) = k := by
  obtain ⟨c,hc⟩ := sign_stable hf
  obtain ⟨t,ht,ht'⟩ := (h.and_eventually hc).exists
  rwa [ht.symm.trans ht']

theorem lift {ι : Type} [Fintype ι] (F : ℝ × ℝ → ℝ) (g : ι → ℝ × ℝ → ℝ)
    (k : ι → SignType) (hf : ∀ u, AnalyticAt ℝ F (0,u))
    (hg : ∀ i u, AnalyticAt ℝ (g i) (0,u))
    (h0 : ∀ u, F (0,u) = 0 → u = 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u ∈ Icc (-1:ℝ) 1, F (t,u) = 0 ∧
      ∀ i, SignType.sign (g i (t,u)) = k i) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ b 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, SignType.sign (g i (t^d,b t)) = k i := by
  obtain ⟨d,hd,B,_,_,hb,hp⟩ := Newton.puiseux (f := F) (show (-1:ℝ) < 1 by norm_num)
    (fun u _ => hf u) (fun h => neg_ne_zero.mpr one_ne_zero (h0 _ h))
    (fun h => one_ne_zero (h0 _ h))
  have ht : Tendsto (fun t : ℝ => t^d) (𝓝[>] 0) (𝓝[>] 0) := by
    have hc : Continuous (fun t : ℝ => t^d) := continuous_id'.pow d
    exact tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto' 0 0 (zero_pow hd.ne')).mono_left
      nhdsWithin_le_nhds,Eventually.mono self_mem_nhdsWithin fun _ h => pow_pos h _⟩
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ b ∈ B, F (t^d,b t) = 0 ∧
      ∀ i, SignType.sign (g i (t^d,b t)) = k i := by
    filter_upwards [ht.eventually h,hp] with t hh hq
    obtain ⟨u,hu,hf',hg'⟩ := hh
    obtain ⟨b,hb',rfl⟩ := hq u hu hf'
    exact ⟨b,hb',hf',hg'⟩
  obtain ⟨b,hb',hh⟩ := (frequently_exists_finset B).mp hr.frequently
  have hb'' := hb b hb'
  have ha : AnalyticAt ℝ (fun t => (t^d,b t)) 0 :=
    (analyticAt_id.pow d).prod hb''
  have he : ((0:ℝ)^d,b 0) = (0,b 0) := by rw [zero_pow hd.ne']
  refine ⟨d,hd,b,hb'',h0 _ ?_,eventually_all.mpr ?_⟩
  · by_contra hn
    have hu : Tendsto (fun t => (t^d,b t)) (𝓝[>] (0:ℝ)) (𝓝 (0,b 0)) :=
      (ht.mono_right nhdsWithin_le_nhds).prodMk_nhds
        (hb''.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    obtain ⟨_,⟨hz,_⟩,hne⟩ := (hh.and_eventually
      (hu.eventually ((hf _).continuousAt.eventually_ne hn))).exists
    exact hne hz
  exact fun i => sign_frequent (f := fun t => g i (t^d,b t))
    ((hg i _).comp_of_eq ha he) (hh.mono fun _ h => h.2 i)

end UniqueCFT.Rigidity.Curve
end
