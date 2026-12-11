module

public import NonGaussianQFT.Energy.TentCost
import NonGaussianQFT.Energy.Covariance
import NonzeroQFT.AtlasUpperCubeGeometry
public import NonzeroQFT.BalancedSusceptibility

/-!
# Extending a potential from the boundary of a cube

A radial hat cuts a potential off at distance `t` from the surface.
The volume of this band is bounded by a constant times its thickness
and the square of the ambient scale. A one-step difference has at most
twice as many sites in its support.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem coord_le_radius (x : Site) (i : Fin 3) : (x i).natAbs ≤ latticeRadius x :=
  Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ _)

private theorem radius_step (i : Fin 3) (x : Site) :
    ((latticeRadius (x - Pi.single i 1) : ℤ) - latticeRadius x).natAbs ≤ 1 := by
  have h₁ : latticeRadius (x - Pi.single i 1) ≤ latticeRadius x + 1 := by
    refine Finset.sup_le_iff.mpr fun j _ => ?_
    have hj := coord_le_radius x j
    simp only [Pi.sub_apply, Pi.single_apply]
    split <;> omega
  have h₂ : latticeRadius x ≤ latticeRadius (x - Pi.single i 1) + 1 := by
    refine Finset.sup_le_iff.mpr fun j _ => ?_
    have hj := coord_le_radius (x - Pi.single i 1) j
    simp only [Pi.sub_apply, Pi.single_apply] at hj
    split at hj <;> omega
  omega

/-- Adding the origin covers the case where the band fills the inner
cube and the truncated natural-number subtraction gives zero. -/
def surfaceBand (s t : ℕ) : Finset Site :=
  insert 0 (box (s + t) \ box (s - t))

private theorem surfaceBand_card {s t R : ℕ} (hs : s ≤ R) (ht : 0 < t) (htr : t ≤ R) :
    ((surfaceBand s t).card : ℝ) ≤ 301 * (R : ℝ) ^ 2 * t := by
  let a : ℝ := 2 * ((s + t : ℕ) : ℝ) + 1
  let b : ℝ := 2 * ((s - t : ℕ) : ℝ) + 1
  have ha : a ≤ 5 * (R : ℝ) := by
    unfold a
    exact_mod_cast (show 2 * (s + t) + 1 ≤ 5 * R by omega)
  have hb : 0 ≤ b := by unfold b; positivity
  have hba : b ≤ a := by
    unfold a b
    exact_mod_cast (show 2 * (s - t) + 1 ≤ 2 * (s + t) + 1 by omega)
  have hdiff : a - b ≤ 4 * (t : ℝ) := by
    rw [sub_le_iff_le_add]
    unfold a b
    exact_mod_cast (show 2 * (s + t) + 1 ≤ 4 * t + (2 * (s - t) + 1) by omega)
  have hsub : box (s - t) ⊆ box (s + t) := fun _ hx =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans (by omega))
  have hc : ((box (s + t) \ box (s - t)).card : ℝ) = a ^ 3 - b ^ 3 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      box_card_cast, box_card_cast]
  have hone : (1 : ℝ) ≤ (R : ℝ)^2 * t := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast ht.trans_le htr))
      (by exact_mod_cast ht)
  calc
    _ ≤ ((box (s + t) \ box (s - t)).card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le (0 : Site) (box (s + t) \ box (s - t))
    _ = (a - b) * (a ^ 2 + a * b + b ^ 2) + 1 := by rw [hc]; ring
    _ ≤ 4 * (t : ℝ) * ((5 * R : ℝ) ^ 2 + 5 * R * (5 * R) + (5 * R) ^ 2) + (R : ℝ) ^ 2 * t := by
      have ha₀ := hb.trans hba
      have hb' := hba.trans ha
      gcongr
    _ = _ := by ring

/-- Multiply a function by a tent in the signed distance to the surface. -/
def surfaceExtension (s t : ℕ) (f : Site → ℝ) : Profile :=
  Finsupp.onFinset (surfaceBand s t)
    (fun x => hat t ((latticeRadius x : ℤ) - s) * f x) fun x h => by
      have hlt : ((latticeRadius x : ℤ) - s).natAbs < t := by
        by_contra! hle
        exact h (by rw [hat_eq_zero_of_le_natAbs hle, zero_mul])
      by_cases hx : x = 0
      · exact Finset.mem_insert.mpr (Or.inl hx)
      have hpos := mt latticeRadius_eq_zero.mp hx
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨mem_box_iff_latticeRadius_le.mpr (by omega),
          mt (mem_box_iff_latticeRadius_le (n := s - t) (x := x)).mp (by omega)⟩))

theorem surfaceExtension_apply (s t : ℕ) (f : Site → ℝ) (x : Site) :
    surfaceExtension s t f x = hat t ((latticeRadius x : ℤ) - s) * f x := rfl

theorem surfaceExtension_trace {s t : ℕ} (ht : 0 < t) (f : Site → ℝ) {x : Site}
    (hx : latticeRadius x = s) : surfaceExtension s t f x = f x := by
  rw [surfaceExtension_apply, hx, sub_self, hat_zero ht, one_mul]

private theorem abs_surfaceExtension_step {t : ℕ} (ht : 0 < t) {M : ℝ} {f : Site → ℝ}
    (hf : ∀ x, |f x| ≤ M)
    (hd : ∀ i : Fin 3, ∀ x, |f (x - Pi.single i 1) - f x| ≤ 3 / (t : ℝ) * M)
    (s : ℕ) (i : Fin 3) (x : Site) :
    |surfaceExtension s t f (x - Pi.single i 1) - surfaceExtension s t f x| ≤
      4 / (t : ℝ) * M := by
  let y := x - Pi.single i (1 : ℤ)
  let H (z : Site) := hat t ((latticeRadius z : ℤ) - s)
  have hhat : |H y - H x| ≤ 1 / (t : ℝ) := by
    refine (abs_hat_sub_le ht _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast radius_step i x) (Nat.cast_nonneg _)
  change |H y * f y - H x * f x| ≤ _
  refine (abs_sub_le _ (H y * f x) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ H y from hat_nonneg _ _)]
  calc
    _ ≤ 1 * (3 / (t : ℝ) * M) + 1 / (t : ℝ) * M :=
      add_le_add (mul_le_mul (hat_le_one _ _) (hd i x) (abs_nonneg _) zero_le_one)
        (mul_le_mul hhat (hf x) (abs_nonneg _) (by positivity))
    _ = _ := by ring

private theorem dot_le_card_mul_sq {u : Profile} {M : ℝ} (hu : ∀ x, |u x| ≤ M) :
    dot u u ≤ (u.support.card : ℝ) * M ^ 2 := by
  rw [dot_eq]
  calc
    _ ≤ ∑ _x ∈ u.support, M ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← sq]
      exact sq_le_sq.mpr ((hu x).trans (le_abs_self _))
    _ = _ := by simp

private theorem cost_le_card_mul_sq {t : ℕ} (ht : 0 < t) {u : Profile} {M : ℝ}
    (hu : ∀ x, |u x| ≤ M)
    (hd : ∀ i : Fin 3, ∀ x, |u (x - Pi.single i 1) - u x| ≤ 4 / (t : ℝ) * M) :
    cost t u ≤ 97 * (u.support.card : ℝ) * M ^ 2 := by
  have hgrad : gradientSq u ≤ 6 * (u.support.card : ℝ) * (4 / (t : ℝ) * M) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, 2 * (u.support.card : ℝ) * (4 / (t : ℝ) * M) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        let z : Site := Pi.single i 1
        have hstep (x : Site) : |(shift z u - u) x| ≤ 4 / (t : ℝ) * M := by
          rw [Finsupp.sub_apply, shift_apply]
          exact hd i x
        refine (dot_le_card_mul_sq hstep).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        have hcard : (shift z u - u).support.card ≤ 2 * u.support.card := by
          refine (Finset.card_le_card Finsupp.support_sub).trans ((Finset.card_union_le _ _).trans ?_)
          rw [support_shift, Finset.card_map, two_mul]
        exact_mod_cast hcard
      _ = _ := by simp; ring
  refine (add_le_add (dot_le_card_mul_sq hu)
    (mul_le_mul_of_nonneg_left hgrad (sq_nonneg (t : ℝ)))).trans_eq ?_
  field_simp
  ring

/-- A potential bounded by M with step size at most 3 M / t has an
extension of cost proportional to the volume of the band times M². -/
theorem cost_surfaceExtension_le {s t R : ℕ} (hs : s ≤ R) (ht : 0 < t) (htr : t ≤ R)
    {M : ℝ} {f : Site → ℝ} (hf : ∀ x, |f x| ≤ M)
    (hd : ∀ i : Fin 3, ∀ x, |f (x - Pi.single i 1) - f x| ≤ 3 / (t : ℝ) * M) :
    cost t (surfaceExtension s t f) ≤ 97 * 301 * (R : ℝ) ^ 2 * M ^ 2 * t := by
  have hu (x : Site) : |surfaceExtension s t f x| ≤ M := by
    rw [surfaceExtension_apply, abs_mul, abs_of_nonneg (hat_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hat_le_one _ _)).trans (hf x)
  have hcard : ((surfaceExtension s t f).support.card : ℝ) ≤ 301 * (R : ℝ) ^ 2 * t :=
    (Nat.cast_le.mpr (Finset.card_le_card Finsupp.support_onFinset_subset)).trans
      (surfaceBand_card hs ht htr)
  refine (cost_le_card_mul_sq ht hu (abs_surfaceExtension_step ht hf hd s)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 97))
    (sq_nonneg M)).trans_eq (by ring)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
