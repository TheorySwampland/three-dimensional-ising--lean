module

public import NonGaussianQFT.Cutoff.Card
public import NonGaussianQFT.Cutoff.FillCost
public import NonGaussianQFT.Cutoff.Record

/-! Under the prefix tail bound, the filled part of a translated tent
costs at most a constant times the tent's energy scale divided by the
number of initial layers. The bound holds on every sufficiently large
finite ambient box, with the probe parameters fixed first. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Filter ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem fill_normalization {B C D Y S α n q : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hY : 0 ≤ Y) (hS : 0 < S)
    (hα : 0 < α) (hn : 1 ≤ n) (hq : q < 1) :
    B / (α*n)^2 / S * (C * Y * (D*S) * (2*n + 4/(1-q))) ≤
      (B * C * D * (2 + 4/(1-q)) / α^2) * Y / n := by
  have hq' := sub_pos.mpr hq
  have htail : 2*n + 4/(1-q) ≤ (2 + 4/(1-q))*n := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hn)
  calc
    _ ≤ B / (α*n)^2 / S * (C * Y * (D*S) * ((2 + 4/(1-q))*n)) := by gcongr
    _ = _ := by field_simp

/-- The geometric scale factor cancels after the record estimate is
applied at the radius actually used in each layer. Early layers cost
a bounded amount each and the sum over later layers stays bounded. -/
theorem HasPrefixTail.exists_fill_bound {ν : CriticalState} {d : ℕ} {α C ρ q C₀ : ℝ}
    (h : HasPrefixTail ν d α C ρ) (hd : 2 ≤ d) (hα : 0 < α) (hC : 0 < C)
    (hρ : 0 < ρ) (_hq : ρ < q) (hq' : q < 1) (h₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ t N n : ℕ, 0 < t → 0 < n → n ≤ N →
      ∀ L : ℝ, 1 ≤ L → L ≤ 2 → L^2*ρ ≤ q → (L^2)^n ≤ 2 →
      let s := rad d t N 0
      let w := (d : ℝ)^24 * L
      (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤ C₀*w^j * boxSusceptibility ν (rad d t N j)) →
      ∀ (i : Fin 3) (a : Site), 3 * (s : ℤ) ≤ 2 * a i →
      ∀ᶠ r in atTop, Grid.attached r i (fun A =>
        energy ν (fill (shift a (tent s)) (layer ν d t N n α a A) (α*(n : ℝ)) N)) ≤
          K * ((s : ℝ)^3 / boxSusceptibility ν s) / n := by
  obtain ⟨B, hB, hcost⟩ := exists_fill_cost_le ν h₀
  obtain ⟨D, hD, hcard⟩ := h.exists_selected_card_le hd hα hC hρ
  have h₀' : 0 < C₀ := zero_lt_one.trans_le h₀
  have hq₀ := sub_pos.mpr hq'
  refine ⟨B * C₀ * D * (2 + 4/(1-q)) / α^2, by positivity, ?_⟩
  intro t N n ht hn hnN L hL hL' hr hpow s w hrec i a ha
  let S := boxSusceptibility ν s
  let Y := (s : ℝ)^3 / S
  let M := fun j A => ((selected ν d t N n α a A j).card : ℝ)
  let P := fun j => w^(j+1) *
    ((rad d t N (j+1) : ℝ)^3 / boxSusceptibility ν (rad d t N (j+1)))
  let b := fun j => if j < n then (1 : ℝ) else ρ^j
  have hS : 0 < S := ν.boxSusceptibility_pos _
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hw : 0 < w := mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (zero_lt_one.trans_le hL)
  have hP (j : ℕ) : 0 ≤ P j := by
    dsimp only [P]
    have := ν.boxSusceptibility_pos (rad d t N (j+1))
    positivity
  have hb (j : ℕ) : 0 ≤ b j := by unfold b; split <;> positivity
  have ht' := hcost d t N hd ht L hL hL' hrec n α (α*n) a
  filter_upwards [hcard t N n ht hnN i a ha] with r hcount
  refine (Grid.attached_mono ht').trans ?_
  change Grid.attached r i (fun A =>
    B / (α*n)^2 / S * ∑ j ∈ Finset.range N, P j * M j A) ≤ _
  rw [Grid.attached_const_mul, Grid.attached_sum r i _ (fun j A => P j * M j A)]
  simp only [Grid.attached_const_mul]
  refine le_trans ?_ (fill_normalization hB h₀' hD hY hS hα
    (by exact_mod_cast hn : 1 ≤ (n : ℝ)) hq')
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (record_geometric_sum_le hρ hq' hL hL' hr hpow N) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hstep : P j ≤ C₀ * Y * (L^2)^(j+1) :=
    record_layer_le ν hL hj' hrec
  calc
    _ ≤ P j * (D * S * b j) :=
      mul_le_mul_of_nonneg_left (hcount j hj'.le) (hP j)
    _ ≤ (C₀ * Y * (L^2)^(j+1)) * (D * S * b j) :=
      mul_le_mul_of_nonneg_right hstep (mul_nonneg (mul_pos hD hS).le (hb j))
    _ = _ := by dsimp only [b]; ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
