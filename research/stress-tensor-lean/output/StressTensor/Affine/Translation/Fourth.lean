module

public import StressTensor.Affine.Translation.Main
public import StressTensor.Affine.Translation.Holder

/-! The power bound with an arbitrary fourth-moment test is uniform
over all low-mode functions of the joint sample. This also allows
a weight from the unused channel of the instrument. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation

variable {D : Finset Site} {ι : Type} [DecidableEq ι] {π : ↥D → ι}
    {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D} {V : Site → Point 2} {C : ℝ}

def Fourth (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D) (V : Site → Point 2)
    (π : ↥D → ι) (C : ℝ) : Prop :=
  ∀ F : Sample D → ℝ, ReadsLow π S F → Measurable F → MemLp F 4 (law ν D) →
    |∫ x, sampleScore ν b S V x * F x ∂law ν D| ≤ C * lpNorm F 4 (law ν D)

theorem Fourth.product (h : Fourth ν b S V π C) (hc : 0 ≤ C)
    {F G : Sample D → ℝ} (hf : ReadsLow π S F) (hg : ReadsLow π S G)
    (hm : Measurable F) (hn : Measurable G)
    (hu : MemLp F 8 (law ν D)) (hv : MemLp G 8 (law ν D)) :
    |∫ x, sampleScore ν b S V x * (F x * G x) ∂law ν D| ≤
      C * lpNorm F 8 (law ν D) * lpNorm G 8 (law ν D) := by
  obtain ⟨hi,he⟩ := product_four hu hv
  rw [mul_assoc]
  exact (h (F*G) (fun i w z => congrArg₂ (· * ·) (hf i w z) (hg i w z))
    (hm.mul hn) hi).trans (mul_le_mul_of_nonneg_left he hc)

theorem exists_fourth_power (ν : CriticalState) {d : ℝ} (hd : 0 < d) (L : ℕ) :
    ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
    ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ (s:ℝ)^η →
      ∀ (D : Finset Site) (o : Site) (b : Site → ℝ) (S : Finset ↥D) (e : Fin 3),
        Geometry ν d L s M D o b S e →
          ∃ (ι : Type) (_de : DecidableEq ι) (π : ↥D → ι) (bad : Finset ↥D),
            Resolution s M b S π bad ∧ Fourth ν b S (translation s e) π (C*(s:ℝ)^(-κ)) := by
  obtain ⟨η,κ,C,hη,hκ,hC,hc⟩ := exists_test_power ν hd L
  obtain ⟨B,hB,hb⟩ := Norm.translation_bound ν hd
  let a := min κ exponent / 12
  have ha : 0 < a := div_pos (lt_min hκ exponent_pos) (by norm_num)
  have hk : 12*a ≤ κ := by unfold a; linarith [min_le_left κ exponent]
  have he : 12*a ≤ exponent := by unfold a; linarith [min_le_right κ exponent]
  let K := max C B
  have hK : 0 < K := lt_max_of_lt_left hC
  refine ⟨min η a,a,K+K,lt_min hη ha,ha,by positivity,?_⟩
  filter_upwards [hc,hb,eventually_ge_atTop 1] with s hs ht hs₁
  intro M hM hm D o b S e hgeo
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs₁
  have hma := hm.trans (Real.rpow_le_rpow_of_exponent_le hs' (min_le_right η a))
  have hmη := hm.trans (Real.rpow_le_rpow_of_exponent_le hs' (min_le_left η a))
  obtain ⟨ι,de,π,bad,hres,hπ⟩ := hs M hM hmη D o b S e hgeo
  have hu := (ht M hM o D hgeo.1 b hgeo.2.2.1 S e).mono
    (mul_le_mul_of_nonneg_right (show B ≤ K from le_max_right _ _) (by positivity))
  have hv := TestBound.mono _ hπ (mul_le_mul_of_nonneg_right
    (show C ≤ K from le_max_left _ _) (by positivity))
  have hr := window_rate hs' (zero_le_one.trans hM) hma ha hk he hK.le
    (zero_le_one : (0:ℝ) ≤ 1) (le_refl (0:ℝ))
  simp only [windowCost, mul_one, mul_zero, zero_mul, add_zero] at hr
  refine ⟨ι,de,π,bad,hres,?_⟩
  intro F hl hf hi
  exact (joint_four hv hu (by positivity : 0 < (s:ℝ)^(6*a)) hl hf hi).trans
    (mul_le_mul_of_nonneg_right hr lpNorm_nonneg)

end StressTensor.Affine.Translation
end
