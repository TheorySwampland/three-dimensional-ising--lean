module

public import UniqueCFT.Analysis.Scaling.Leading

/-! A constant sequence has no nonzero coefficient at any expanding
base. In particular it vanishes when its neutral coefficient does. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter Finset
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} {s : Finset ℝ} {c : ℝ → F}

theorem Expansion.constant_zero (h : Expansion s (fun _ => x) c)
    (hs : ∀ t ∈ s, 1 ≤ t) (hz : 1 ∈ s → c 1 = 0) : x = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · subst s
      have h' : Tendsto (fun _ : ℕ => x) atTop (𝓝 0) := by
        simpa only [Expansion,sum_empty,sub_zero] using h
      exact tendsto_nhds_unique tendsto_const_nhds h'
    let t := s.max' he
    have ht : t ∈ s := s.max'_mem he
    have hc : c t = 0 := by
      rcases (hs _ ht).eq_or_lt with hh|hh
      · rw [← hh]
        exact hz (hh.symm ▸ ht)
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (zero_le_one.trans hh.le)) (inv_lt_one_of_one_lt₀ hh)
      exact tendsto_nhds_unique (h.leading hs ht (fun z hz => le_max' s z hz))
        (by simpa only [zero_smul] using hp.smul_const x)
    exact ih (s.erase t) (erase_ssubset ht)
      (by simpa only [hc,smul_zero,sub_zero] using h.erase ht)
      (fun z hz => hs z (mem_of_mem_erase hz)) (fun ho => hz (mem_of_mem_erase ho))

end UniqueCFT.Scaling
end
