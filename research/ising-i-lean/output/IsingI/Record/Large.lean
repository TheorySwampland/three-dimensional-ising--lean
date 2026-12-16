module

public import IsingI.Record.Rounding
public import IsingI.Record.Unbounded

/-! A long tent chain in the absence of a uniform square bubble bound.
The chain ends at a prescribed buffer above a dyadic bubble record. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

/-- Choose the outer comparison constant before any annular parameters.
The exponent loss is chosen after d and L. Then any buffer multiple M is
allowed, changing only the terminal mass constant J. Both a lower bound R
for the record and a minimum chain length can be prescribed independently. -/
theorem exists_large_record_chain (ν : CriticalState) (h : ¬ UniformBubble ν)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ d : ℕ, 2 ≤ d → ∀ L : ℝ, 1 < L →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ R M : ℕ, 1 ≤ M →
        ∃ J : ℝ, 0 < J ∧ ∀ N₀ : ℕ,
          ∃ r t N : ℕ, 0 < r ∧ R ≤ r ∧ IsBubbleRecord ν δ r ∧
            M * r ≤ t ∧ t < d^16 * (M * r) ∧ N₀ ≤ N ∧
            let s := rad d t N 0
            boxSusceptibility ν (s*m^4) ≤ 4 * (m : ℝ)^7 * boxSusceptibility ν s ∧
            (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤
              C₀ * ((d : ℝ)^24 * L)^j * boxSusceptibility ν (rad d t N j)) ∧
            boxSusceptibility ν s ^ 2 / (s : ℝ)^3 ≤
              J * (boxSusceptibility ν r ^ 2 / (r : ℝ)^3) * (L^2)^N := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have ha : 1 ≤ 2 * (m : ℝ)^4 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm')
  refine ⟨(2 * (m : ℝ)^4)^2, one_le_pow₀ ha, ?_⟩
  intro d hd L hL
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
  obtain ⟨ε, hε, hub⟩ := Record.exists_unbounded_exponent ν
  obtain ⟨σ, hσ, hσ', hcost⟩ := exists_low_exponent hd' hL
  let δ := min ε σ
  have hδ : 0 < δ := lt_min hε hσ
  have hδ' : δ < 1/4 := (min_le_right _ _).trans_lt hσ'
  have hstep : (d : ℝ)^(16 * δ) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega))
      (mul_le_mul_of_nonneg_left (min_le_right ε σ) (by norm_num))).trans hcost
  refine ⟨δ, hδ, hδ', ?_⟩
  intro R M hM
  let A := 2 * (m : ℝ)^4 * ((d : ℝ)^16 * M)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le ha
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega)))
      (by exact_mod_cast hM))
  have hA' : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A^4, by positivity, ?_⟩
  intro N₀
  let H := (d^16)^N₀ * m^4 * M
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨r, n, hr, hrR, hn, hrec⟩ :=
    Record.exists_large_record_interval ν h hδ (hub δ hδ (min_le_left _ _)) R H hH
  have hr₀ := hr.pos
  have hMr : 0 < M * r := Nat.mul_pos hM hr₀
  have hn₀ : (d^16)^N₀ * m^4 * (M * r) ≤ n := by
    rw [← mul_assoc]
    exact hn.le
  obtain ⟨t, N, ht, ht', hN, hsn, hns⟩ := Record.exists_buffered_rad hd hm hMr hn₀
  let s := rad d t N 0
  have hrt : r ≤ t := (Nat.le_mul_of_pos_left r hM).trans ht
  have ht₀ := hr₀.trans_le hrt
  have hrs : r ≤ s := by
    refine hrt.trans ?_
    simpa only [rad_last] using rad_antitone hd₀ t N (Nat.zero_le N)
  have hs := hr₀.trans_le hrs
  have hsn' : s ≤ n := (Nat.le_mul_of_pos_right s (pow_pos hm 4)).trans hsn
  have hns' : (n : ℝ) ≤ 2 * (s : ℝ) * m^4 := by exact_mod_cast hns.le
  have hmon := Record.susceptibility_mono ν
  have hp : 0 ≤ (3 + 2*δ)/2 := by positivity
  refine ⟨r, t, N, hr₀, hrR, hr, ht, ht', hN, ?_, ?_, ?_⟩
  · refine (hmon hsn).trans ((hrec s hrs hsn').trans
      (mul_le_mul_of_nonneg_right ?_ (ν.boxSusceptibility_pos s).le))
    refine (Real.rpow_le_rpow (by positivity) ?_ hp).trans
      (Record.enlargement_bound hm' (by linarith))
    apply (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr
    linarith only [hns']
  · intro j hj
    let u := rad d t N j
    have hru : r ≤ u := by
      refine hrt.trans ?_
      simpa only [rad_last] using rad_antitone hd₀ t N hj
    have hu : 0 < u := hr₀.trans_le hru
    have hus : u ≤ s := rad_antitone hd₀ t N (Nat.zero_le j)
    have he : (u : ℝ) * (d : ℝ)^(16*j) = (s : ℝ) := by
      exact_mod_cast (by simpa [u, s] using rad_mul d t (Nat.zero_le j) hj :
        u * d^(16*j) = s)
    refine (hmon hsn').trans ((hrec u hru (hus.trans hsn')).trans
      (mul_le_mul_of_nonneg_right ?_ (ν.boxSusceptibility_pos u).le))
    refine (Real.rpow_le_rpow (by positivity) ?_ hp).trans
      (Record.inner_bound ha hd' hδ' hstep j)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hu)).mpr
    rw [← he] at hns'
    linarith only [hns']
  · refine Record.terminal_bound ν hr₀ hd₀ hrt hδ hδ' hstep hsn'
      (hrec r le_rfl (hrs.trans hsn')) hA ?_
    have htℝ : (t : ℝ) ≤ (d : ℝ)^16 * ((M : ℝ) * r) := by exact_mod_cast ht'.le
    have he : (s : ℝ) = (t : ℝ) * (d : ℝ)^(16*N) := by simp [s, rad]
    calc
      _ ≤ 2 * (s : ℝ) * m^4 := hns'
      _ ≤ 2 * (((d : ℝ)^16 * ((M : ℝ) * r)) * (d : ℝ)^(16*N)) * m^4 := by
        rw [he]
        gcongr
      _ = _ := by unfold A; ring

end IsingI
end
