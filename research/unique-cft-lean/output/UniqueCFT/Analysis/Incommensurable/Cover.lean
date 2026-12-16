module

public import UniqueCFT.Analysis.Incommensurable

/-! A convergence criterion for two complete geometric meshes. Compactness
of a ratio interval suffices. No uniform modulus on the target space is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set
open scoped Topology

variable {b d : ℝ}

/-- A geometric mesh with base greater than one tends to zero from above. -/
theorem tendsto_inverse_geometric (hb : 1 < b) :
    Tendsto (fun j : ℕ => (b ^ j)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb)

/-- Any positive mesh tending to zero has a subsequence of the form
`rⱼ b⁻ⁿʲ`, where the exponents tend to infinity and the multipliers have
a limit in the compact interval from `1/b` to `1`. -/
theorem geometric_mesh_subseq (hb : 1 < b) {a : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (ha0 : Tendsto a atTop (𝓝 0)) :
    ∃ (φ n : ℕ → ℕ) (s : ℝ), StrictMono φ ∧ Tendsto n atTop atTop ∧
      s ∈ Icc b⁻¹ 1 ∧ Tendsto (fun j => a (φ j) * b ^ n j) atTop (𝓝 s) := by
  have ht : Tendsto (fun j => (a j)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall ha⟩)
  choose k hk using fun j => exists_nat_pow_near (le_max_left 1 (a j)⁻¹) hb
  have htop : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (b ^ N))] with j hj
    by_contra! h
    exact (hk j).2.not_ge ((pow_le_pow_right₀ hb.le (Nat.succ_le_of_lt h)).trans
      (hj.trans (le_max_right _ _)))
  have hbound : ∀ᶠ j in atTop, a j * b ^ k j ∈ Icc b⁻¹ 1 := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
    have h := hk j
    rw [max_eq_right hj] at h
    have lo := mul_le_mul_of_nonneg_left h.2.le (ha j).le
    have hi := mul_le_mul_of_nonneg_left h.1 (ha j).le
    rw [mul_inv_cancel₀ (ha j).ne', pow_succ, ← mul_assoc] at lo
    rw [mul_inv_cancel₀ (ha j).ne'] at hi
    exact ⟨(inv_le_iff_one_le_mul₀ (zero_lt_one.trans hb)).mpr lo, hi⟩
  obtain ⟨s, hs, φ, hφ, hr⟩ := isCompact_Icc.tendsto_subseq' hbound.frequently
  exact ⟨φ, k ∘ φ, s, hφ, htop.comp hφ.tendsto_atTop, hs, hr⟩

/-- If every asymptotically fixed change of scale on a geometric mesh has
a limit depending only on the ratio, convergence on a second, incommensurable
mesh identifies all of these limits. The statement allows arbitrary Hausdorff
targets. Only ratios from `1/b` to `1` are used. -/
theorem tendsto_of_two_geometric_meshes {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℝ → E} {u v : E} (hb : 1 < b) (hd : 1 < d)
    (hirr : Irrational (Real.log b / Real.log d))
    (hu : Tendsto (fun j : ℕ => F ((b ^ j)⁻¹)) atTop (𝓝 u))
    (hv : Tendsto (fun j : ℕ => F ((d ^ j)⁻¹)) atTop (𝓝 v))
    (hchange : ∀ s ∈ Icc b⁻¹ 1, ∃ t : E, ∀ (n : ℕ → ℕ) (r : ℕ → ℝ),
      Tendsto n atTop atTop → (∀ j, 0 < r j) → Tendsto r atTop (𝓝 s) →
      Tendsto (fun j => F (r j * (b ^ n j)⁻¹)) atTop (𝓝 t)) :
    u = v ∧ Tendsto F (𝓝[>] 0) (𝓝 u) := by
  have hb0 := zero_lt_one.trans hb
  have hd0 := zero_lt_one.trans hd
  have hv' : Tendsto F (𝓝[>] 0) (𝓝 v) := by
    refine tendsto_of_subseq_tendsto fun a ha => ?_
    obtain ⟨ha0, hp⟩ := tendsto_nhdsWithin_iff.mp ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp hp
    let a' := fun j => a (j + N)
    have hp' (j) : 0 < a' j := hN _ (Nat.le_add_left N j)
    obtain ⟨φ, n, s, _, hn, hs, hr⟩ :=
      geometric_mesh_subseq hb hp' (ha0.comp (tendsto_add_atTop_nat N))
    obtain ⟨t, ht⟩ := hchange s hs
    obtain ⟨k, l, hk, hl, hkl⟩ :=
      geometric_ratio_tendsto hb hd hirr ((inv_pos.mpr hb0).trans_le hs.1)
    -- At ratio s the second mesh identifies the same limit t as the chosen subsequence.
    have hid : Tendsto (fun j => F ((d ^ l j)⁻¹)) atTop (𝓝 t) := by
      refine (ht k _ hk (fun j => div_pos (pow_pos hb0 _) (pow_pos hd0 _)) hkl).congr ?_
      intro j
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (pow_pos hb0 _).ne', one_mul]
    obtain rfl : t = v := tendsto_nhds_unique hid (hv.comp hl)
    refine ⟨fun j => φ j + N, (ht n _ hn (fun j => mul_pos (hp' _) (pow_pos hb0 _)) hr).congr ?_⟩
    intro j
    rw [mul_inv_cancel_right₀ (pow_pos hb0 _).ne']
  have heq := tendsto_nhds_unique hu (hv'.comp (tendsto_inverse_geometric hb))
  exact ⟨heq, heq.symm ▸ hv'⟩

end UniqueCFT
end
