module

public import StressTensor.Affine.Translation.Lattice
public import StressTensor.Affine.Replica.Rate

/-! For every fixed family of masks the mean translation score decays
by a power of the grid width. The remaining velocity norm is stated
separately, in the law of the actual reports. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter QFTModel.Ising3D UniqueCFT.Observation
open UniqueCFT.Observation.Mixture
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {Ω E B : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ E] [MeasurableSpace E]

theorem Input.mono {p : Ω → ℝ} {S : Ω → E} {T : Ω → B} {t C C' J : ℝ}
    (h : Input p S T t C J) (hc : C ≤ C') : Input p S T t C' J :=
  ⟨h.positive.mono hc, h.negative.mono hc, h.low.trans hc, h.high⟩

/-- A single polynomial scale accommodates both deterministic block mass
and the edge contribution of a low displacement. -/
theorem block_scale {s n m C : ℝ} (hs : 1 ≤ s) (hm : 0 ≤ m)
    (hn : n ≤ 8 * s ^ (6*exponent))
    (hC : 32 ≤ C) (hC' : 256 * m ≤ C) :
    let K := C * s ^ ((1:ℝ)/1000)
    1 ≤ K ∧ 4*n ≤ K ∧ 4*n * (m / (s^(-exponent)/2)^3) ≤ K := by
  have hs' := zero_lt_one.trans_le hs
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hs (by norm_num)),
    ?_, ?_⟩
  · calc
      4*n ≤ 32 * s^(6*exponent) := by linarith only [hn]
      _ ≤ _ := mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hs
        (by norm_num [exponent])) (by positivity) (by linarith)
  calc
    4*n * (m / (s^(-exponent)/2)^3) ≤
        4*(8 * s ^ (6*exponent)) * (m / (s^(-exponent)/2)^3) := by
      gcongr
    _ = 256*m * s^(9*exponent) := by
      rw [Real.rpow_neg hs'.le, div_pow, inv_pow,
        show 9*exponent = 6*exponent + exponent * ((3:ℕ):ℝ) by norm_num [exponent],
        Real.rpow_add hs', Real.rpow_mul_natCast hs'.le]
      have hp : 0 < s^exponent := by positivity
      field_simp
      ring
    _ ≤ _ := mul_le_mul hC' (Real.rpow_le_rpow_of_exponent_le hs
      (by norm_num [exponent])) (by positivity) (by linarith)

theorem exponent_pos : 0 < exponent := by norm_num [exponent]
theorem exponent_lt_one : exponent < 1 := by norm_num [exponent]

/-- The low report partition supplied by the power estimate.
The mask need only be constant outside a controlled family of blocks. -/
structure Resolution {D : Finset Site} {κ : Type} (s M : ℝ) (b : Site → ℝ)
    (S : Finset ↥D) (π : ↥D → κ) (bad : Finset ↥D) : Prop where
  diameter : ∀ i j, π i = π j → (latticeRadius (i.val-j.val):ℝ) ≤ 2*s^(-exponent)*s
  card : (bad.card:ℝ) ≤ s^(-exponent)*M^3*s^3
  mask : ∀ i j, π i = π j → i ∉ bad → Amplified.mask S b i.val = Amplified.mask S b j.val

/-- Any bounded test depending jointly on the spins and the low report
can be inserted before the noise integration. -/
def TestPower (ν : CriticalState) (d : ℝ) (L : ℕ) : Prop :=
  ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
    ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ (s:ℝ)^η →
      ∀ (D : Finset Site) (o : Site) (b : Site → ℝ) (S : Finset ↥D) (e : Fin 3),
        Geometry ν d L s M D o b S e →
          ∃ (ι : Type) (_de : DecidableEq ι) (π : ↥D → ι) (bad : Finset ↥D),
            Resolution s M b S π bad ∧
            TestBound (Amplified.lowSplit π) (prior ν D) (signal D b)
              (direction D b (translation s e) 0) (masked D b S) (C * (s:ℝ)^(-κ))

/-- The real finite-prior law and every admissible mask use the same
small exponent. The input here is a uniform second-moment estimate for
the score itself, with no decay postulated. -/
theorem test_power (ν : CriticalState) {d : ℝ} (hd : 0 < d) (L : ℕ)
    (hσ : Norm.TranslationBound ν d) : TestPower ν d L := by
  obtain ⟨B, hb, hB⟩ := hσ
  obtain ⟨G,hG⟩ := Edge.exists_row_control ν
  obtain ⟨α,θ₀,A,J,hα,hθ₀,hA,hJ,hi⟩ :=
    Amplified.exists_input_pair ν hd exponent_pos exponent_lt_one
  let m := 36 * G * (L:ℝ)^2 * d
  have hG' := hG.1
  have hm : 0 ≤ m := by unfold m; positivity
  let C := 32 + 256*m + A + B
  have hc : 0 < C := by unfold C; positivity
  have hc' : 32 ≤ C := by unfold C; linarith
  have hcm : 256*m ≤ C := by unfold C; linarith
  have hca : A ≤ C := by unfold C; linarith
  have hcb : B ≤ C := by unfold C; linarith
  obtain ⟨θ,η,R,hθ,_,_,hη,hR,hr⟩ := Replica.score_rate hc hJ hθ₀
  refine ⟨min α η, θ/2, R, lt_min hα hη, by positivity, hR, ?_⟩
  have ht := (tendsto_rpow_atTop (show 0 < 20*θ₀ by positivity)).eventually
    (eventually_ge_atTop (8 * order))
  filter_upwards [hB, tendsto_natCast_atTop_atTop.eventually hi,
    tendsto_natCast_atTop_atTop.eventually hr, tendsto_natCast_atTop_atTop.eventually ht,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with s hscore hinput hrate horder hs
  intro M hM hM' D o b S e hgeo
  obtain ⟨ho, hv, hw, κ, ft, de, π, bad, bad', hn, hP, hπ, hc₁, hg₁, hc₂, hg₂⟩ := hgeo
  have hMα := hM'.trans (Real.rpow_le_rpow_of_exponent_le hs (min_le_left α η))
  have hMη := hM'.trans (Real.rpow_le_rpow_of_exponent_le hs (min_le_right α η))
  obtain ⟨hX,hY⟩ := hinput M hM hMα D b π S bad bad' hv (fun i _ => hw i)
    hπ hc₁ hg₁ hc₂ hg₂
  have hbb := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hca (show 0 ≤ M^6 by positivity))
  have hb' := (hscore M hM o D ho b hw S e).mono
    (mul_le_mul_of_nonneg_right hcb (show 0 ≤ M^3 by positivity))
  obtain ⟨hk1, hk, hk'⟩ := block_scale hs hm hn hc' hcm
  have he : 0 < (s:ℝ)^(-θ) := by positivity
  have hd' : (s:ℝ)^(-4*θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
  have h := lattice_test_bound hP hG hk1 (Real.one_le_rpow hs hθ.le) hk hk'
    (hX.mono hbb) (hY.mono hbb) he (by positivity) hd' horder hb'
  rw [neg_div] at hrate
  exact ⟨κ, de, π, bad', ⟨hπ, hc₂, hg₂⟩, TestBound.mono _ h
    (hrate M _ hM hMη (zero_le_one.trans hk1) le_rfl)⟩

theorem TestPower.mean {ν : CriticalState} {d : ℝ} {L : ℕ}
    (h : TestPower ν d L) : Power ν d L := by
  obtain ⟨η, κ, C, hη, hκ, hC, H⟩ := h
  refine ⟨η, κ, C, hη, hκ, hC, ?_⟩
  filter_upwards [H] with s hs
  intro M hm hM D o b S e hD
  obtain ⟨ι, de, π, bad, _, hπ⟩ := hs M hm hM D o b S e hD
  exact size_of_test_bound hπ

theorem mean_score_power (ν : CriticalState) {d : ℝ} (hd : 0 < d) (L : ℕ)
    (hσ : Norm.TranslationBound ν d) : Power ν d L :=
  (test_power ν hd L hσ).mean

end StressTensor.Affine.Translation
end
