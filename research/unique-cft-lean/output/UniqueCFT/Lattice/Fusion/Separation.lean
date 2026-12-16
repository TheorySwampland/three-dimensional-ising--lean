module

public import UniqueCFT.Lattice.Fusion.Reading

/-!
# Separation of the two endpoint coefficients

Each shell uses the same outer coefficient. The finitely many inner
coefficients use only the first probe and the geometry of the shells.
The choice of the later of two sampled shells is independent of both.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

variable {ι : Type*} {N : ℕ} {S : Fin N → Finset ι} {U A B : ι → ℝ}
    {P : ι → ι → ℝ} {K v δ τ : ℝ}

def leftMean (S : Fin N → Finset ι) (U : ι → ℝ) := wide fun i => avg (S i) U

/-- Pointwise approximation by one-sided observations. -/
structure Separated (S : Fin N → Finset ι) (A B U : ι → ℝ) (v K τ : ℝ) : Prop where
  left : ∀ i z, z ∈ S i → |A z - U z| ≤ τ
  right : ∀ i z, z ∈ S i → |B z - v| ≤ τ
  bound : ∀ i z, z ∈ S i → |U z| ≤ K
  outer : |v| ≤ K

theorem abs_wide_sub_le {f g : Fin N → ℝ} (hn : 0 < N)
    (h : ∀ i, |f i - g i| ≤ τ) : |wide f - wide g| ≤ τ := by
  rw [wide_avg hn, wide_avg hn]
  have : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  exact abs_avg_sub_le Finset.univ_nonempty fun _ _ =>
    abs_avg_sub_le Finset.univ_nonempty fun _ _ => h _

theorem leftMean_le (hn : 0 < N) (hs : ∀ i, (S i).Nonempty)
    (h : ∀ i z, z ∈ S i → |U z| ≤ K) : |leftMean S U| ≤ K := by
  have : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  have step {α : Type} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
      (hf : ∀ x ∈ s, |f x| ≤ K) : |avg s f| ≤ K :=
    abs_le.mpr ⟨le_avg hs (fun x hx => (abs_le.mp (hf x hx)).1),
      avg_le hs (fun x hx => (abs_le.mp (hf x hx)).2)⟩
  rw [leftMean, wide_avg hn]
  apply step Finset.univ_nonempty
  intro i _
  apply step Finset.univ_nonempty
  exact fun j _ => abs_le.mpr ⟨le_avg (hs _) (fun x hx => (abs_le.mp (h _ x hx)).1),
    avg_le (hs _) (fun x hx => (abs_le.mp (h _ x hx)).2)⟩

theorem Profile.approx (f : Profile S A B P K δ) (s : Separated S A B U v K τ) (hn : 0 < N) :
    |wide (response S A B) - leftMean S U * v| ≤ 2*K*τ := by
  have he : leftMean S U * v = wide (response S U (fun _ => v)) := by
    simp only [leftMean, wide, response, avg, mul_assoc, Finset.sum_mul]
  rw [he]
  refine abs_wide_sub_le hn fun i => abs_avg_sub_le (f.nonempty i) fun z hz => ?_
  have h₁ := mul_le_mul (s.left i z hz) ((abs_of_nonneg (f.right i z hz).1).le.trans
    (f.right i z hz).2) (abs_nonneg _) ((abs_nonneg _).trans (s.left i z hz))
  have h₂ := mul_le_mul (s.bound i z hz) (s.right i z hz) (abs_nonneg _)
    ((abs_nonneg _).trans (s.bound i z hz))
  rw [show A z * B z - U z * v = (A z - U z) * B z + U z * (B z - v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem avg₂_le_of_sum {T : Finset ι} (ht : T.Nonempty) {Q : ι → ι → ℝ}
    (h : ∑ i ∈ T, ∑ j ∈ T, Q i j ≤ K * (T.card : ℝ)^2) :
    avg₂ T T Q ≤ K := by
  have hp : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
  simp only [avg₂, avg, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (inv_nonneg.mpr hp.le)) (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)

theorem avg₂_le_of_le_add {T : Finset ι} (ht : T.Nonempty) {Q : ι → ι → ℝ}
    (h : ∀ i ∈ T, ∀ j ∈ T, P i j ≤ Q i j + τ) :
    avg₂ T T P ≤ avg₂ T T Q + τ := by
  have h₁ : avg₂ T T P ≤ avg₂ T T (fun i j => Q i j + τ) :=
    avg_mono fun i hi => avg_mono fun j hj => h i hi j hj
  apply h₁.trans_eq
  have ht' (b : ι → ℝ) : avg T (fun j => b j + τ) = avg T b + τ := by
    conv_rhs => rhs; rw [← avg_const ht τ]
    simp only [avg, Finset.sum_add_distrib, mul_add]
  simp only [avg₂, ht']

end UniqueCFT.Fusion

end
