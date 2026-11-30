module

public import NonzeroQFT.CurrentPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pairing estimates for the chain with finitely many endpoint insertions in
§7.1–7.2 of the rotation audit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

private abbrev Label (m : ℕ) := Fin m × Fin 2
private abbrev Partner (m : ℕ) := {j : Label (m + 1) // j ≠ (0, 0)}

private def residualEmbedding {I : Type*} {m : ℕ} (e : Label (m + 1) ↪ I)
    (j : Partner m) : Label m ↪ I :=
  (wickTailAfter j).toEmbedding.trans ((Function.Embedding.subtype _).trans e)

private theorem sum_partner_le_row {I : Type*} [DecidableEq I] {m : ℕ}
    (e : Label (m + 1) ↪ I) (S : Finset I) (he : ∀ i, e i ∈ S)
    (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ j : Partner m, w (e j.val)) ≤ ∑ a ∈ S.erase (e (0, 0)), w a := by
  let p : Partner m ↪ I := (Function.Embedding.subtype _).trans e
  have hsub : Finset.univ.map p ⊆ S.erase (e (0, 0)) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_erase.mpr ⟨e.injective.ne j.property, he j.val⟩
  change (∑ j : Partner m, w (p j)) ≤ _
  rw [← Finset.sum_map Finset.univ p w]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw _)

private theorem wickSum_embed_le_row_bound {I : Type*} [DecidableEq I]
    (q : I → I → ℝ) (hsymm : ∀ a b, q a b = q b a) (hnonneg : ∀ a b, 0 ≤ q a b)
    (S : Finset I) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ a ∈ S, ∑ b ∈ S.erase a, q a b ≤ K)
    {m : ℕ} (e : Label m ↪ I) (he : ∀ i, e i ∈ S) :
    wickSum m (fun x y => q (e x) (e y)) ≤ K ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [wickSum_succ m _ (fun x y => hsymm (e x) (e y))]
      calc
        _ ≤ ∑ j : Partner m, q (e (0, 0)) (e j.val) * K ^ m :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (ih (residualEmbedding e j) (fun i => he (wickTailAfter j i).val)) (hnonneg _ _)
        _ = (∑ j : Partner m, q (e (0, 0)) (e j.val)) * K ^ m := by
          rw [Finset.sum_mul]
        _ ≤ K ^ (m + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right
            ((sum_partner_le_row e S he (q (e (0, 0))) (hnonneg _)).trans (hrow _ (he _)))
            (pow_nonneg hK _)

/-- A nonnegative symmetric matrix with off-diagonal row sums bounded by K has
Wick sum at most K to the number of pairs. -/
theorem wickSum_le_pow_of_row_bound {m : ℕ}
    (q : (Fin m × Fin 2) → (Fin m × Fin 2) → ℝ)
    (hsymm : ∀ a b, q a b = q b a) (hnonneg : ∀ a b, 0 ≤ q a b)
    {K : ℝ} (hK : 0 ≤ K) (hrow : ∀ a, ∑ b ∈ Finset.univ.erase a, q a b ≤ K) :
    wickSum m q ≤ K ^ m :=
  wickSum_embed_le_row_bound q hsymm hnonneg Finset.univ hK (fun a _ => hrow a)
    (Function.Embedding.refl _) (fun _ => Finset.mem_univ _)

private theorem wickSum_embed_le_chain_rows_endpoint {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → I → ℝ) (hsymm : ∀ a b, q a b = q b a) (hnonneg : ∀ a b, 0 ≤ q a b)
    (S E : Finset I) {K L B : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hrow : ∀ a ∈ S, ∑ b ∈ S.erase a, q a b ≤ K)
    (hedge : ∀ a ∉ S, ∀ b ≠ a, q a b ≤ L)
    (hB : 1 ≤ B) (hBL : (Fintype.card I : ℝ) * L ≤ B)
    {m : ℕ} (e : Label m ↪ I) (he : ∀ i, e i ∈ S ∨ e i ∈ E) :
    wickSum m (fun x y => q (e x) (e y)) ≤ B ^ E.card * (1 + K) ^ (S.card / 2) := by
  have hbase : 1 ≤ 1 + K := by linarith
  have hbase0 : 0 ≤ 1 + K := by positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  induction m generalizing E with
  | zero =>
      rw [wickSum_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hbase)
  | succ m ih =>
      by_cases hchain : ∀ i, e i ∈ S
      · have hcard : 2 * (m + 1) ≤ S.card := by
          have hsub : Finset.univ.map e ⊆ S := by
            intro a ha
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
            exact hchain i
          simpa [Label, Nat.mul_comm] using Finset.card_le_card hsub
        have hm : m + 1 ≤ S.card / 2 := by omega
        calc
          _ ≤ K ^ (m + 1) := wickSum_embed_le_row_bound q hsymm hnonneg S hK hrow e hchain
          _ ≤ (1 + K) ^ (m + 1) := pow_le_pow_left₀ hK (by linarith) _
          _ ≤ (1 + K) ^ (S.card / 2) := pow_le_pow_right₀ hbase hm
          _ ≤ _ := le_mul_of_one_le_left (pow_nonneg hbase0 _) (one_le_pow₀ hB)
      · obtain ⟨a, ha⟩ := not_forall.mp hchain
        let π := Equiv.swap ((0, 0) : Label (m + 1)) a
        let e' := π.toEmbedding.trans e
        have he' (i : Label (m + 1)) : e' i ∈ S ∨ e' i ∈ E := he (π i)
        have hS' : e' (0, 0) ∉ S := by simpa [e', π] using ha
        have hE' : e' (0, 0) ∈ E := (he' _).resolve_left hS'
        rw [← wickSum_reindex (fun x y => q (e x) (e y)) π]
        change wickSum (m + 1) (fun x y => q (e' x) (e' y)) ≤ _
        rw [wickSum_succ m _ (fun x y => hsymm (e' x) (e' y))]
        have hres (j : Partner m) (i : Label m) :
            residualEmbedding e' j i ∈ S ∨ residualEmbedding e' j i ∈ E.erase (e' (0, 0)) :=
          (he' (wickTailAfter j i).val).imp id fun hi =>
            Finset.mem_erase.mpr ⟨e'.injective.ne (wickTailAfter j i).property.1, hi⟩
        have hsum : (∑ j : Partner m, q (e' (0, 0)) (e' j.val)) ≤ B := by
          have hcard : Fintype.card (Partner m) ≤ Fintype.card I :=
            Fintype.card_le_of_embedding ((Function.Embedding.subtype _).trans e')
          calc
            _ ≤ ∑ _j : Partner m, L :=
              Finset.sum_le_sum fun j _ => hedge _ hS' _ (e'.injective.ne j.property)
            _ = (Fintype.card (Partner m) : ℝ) * L := by simp [nsmul_eq_mul]
            _ ≤ (Fintype.card I : ℝ) * L :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
            _ ≤ B := hBL
        let P := B ^ (E.erase (e' (0, 0))).card * (1 + K) ^ (S.card / 2)
        calc
          _ ≤ ∑ j : Partner m, q (e' (0, 0)) (e' j.val) * P :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (ih (E.erase _) (residualEmbedding e' j) (hres j)) (hnonneg _ _)
          _ = (∑ j : Partner m, q (e' (0, 0)) (e' j.val)) * P := by rw [Finset.sum_mul]
          _ ≤ B * P := mul_le_mul_of_nonneg_right hsum (by dsimp [P]; positivity)
          _ = _ := by
            rw [← Finset.card_erase_add_one hE', pow_succ', mul_assoc]

/-- A chain of 2 * N labels contributes only the N-th power of its row bound
enlarged by one. The 2 * k remaining labels cost a polynomial of degree at most 2 * k
in the chain length, with a coefficient independent of the chain row bound. -/
theorem wickSum_le_chain_rows_endpoint {N k : ℕ}
    (q : (Fin (N + k) × Fin 2) → (Fin (N + k) × Fin 2) → ℝ)
    (S : Finset (Fin (N + k) × Fin 2)) (hS : S.card = 2 * N)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hsymm : ∀ a b, q a b = q b a) (hnonneg : ∀ a b, 0 ≤ q a b)
    (hrow : ∀ a ∈ S, ∑ b ∈ S.erase a, q a b ≤ K)
    (hedge : ∀ a ∉ S, ∀ b ≠ a, q a b ≤ L) :
    wickSum (N + k) q ≤
      (2 * ((k : ℝ) + 1) * max 1 L) ^ (2 * k) * ((N : ℝ) + 1) ^ (2 * k) * (1 + K) ^ N := by
  let I := Fin (N + k) × Fin 2
  let B := 2 * ((k : ℝ) + 1) * max 1 L * ((N : ℝ) + 1)
  have hcard : Fintype.card I = 2 * (N + k) := by simp [I, Nat.mul_comm]
  have hC : 1 ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hN : 1 ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hL' : 1 ≤ max 1 L := le_max_left _ _
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hL') hN
  have hBL : (Fintype.card I : ℝ) * L ≤ B := by
    have hNM : (Fintype.card I : ℝ) ≤ 2 * ((k : ℝ) + 1) * ((N : ℝ) + 1) := by
      rw [hcard]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) N)]
    calc
      _ ≤ (2 * ((k : ℝ) + 1) * ((N : ℝ) + 1)) * max 1 L :=
        mul_le_mul hNM (le_max_right _ _) hL (by positivity)
      _ = B := by dsimp [B]; ring
  have hE : (Finset.univ \ S).card = 2 * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    change Fintype.card I - S.card = _
    rw [hcard, hS]
    omega
  have h := wickSum_embed_le_chain_rows_endpoint q hsymm hnonneg S (Finset.univ \ S)
    hK hL hrow hedge hB hBL (Function.Embedding.refl I) (fun i => by
      by_cases hi : i ∈ S
      · exact Or.inl hi
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩))
  have hNcard : S.card / 2 = N := by omega
  change wickSum (N + k) q ≤ B ^ (Finset.univ \ S).card * (1 + K) ^ (S.card / 2) at h
  simpa only [hE, hNcard, B, mul_pow] using h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
