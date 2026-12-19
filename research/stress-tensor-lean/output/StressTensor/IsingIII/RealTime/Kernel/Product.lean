module

public import UniqueCFT.Conformal.Spectrum.Limit

/-! A change of representation at each intermediate plane of a finite
ordered product. The last equation is tested on the vacuum alone and
the first change cancels against the bra. This includes the empty word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Kernel

open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {R : WightmanFamily 2} {n : ℕ}

abbrev Op (R : WightmanFamily 2) := GNS.space R →L[ℂ] GNS.space R

def expectation (P : Fin n → Op R) : ℂ :=
  ⟪GNS.vacuum R, (List.ofFn P).prod (GNS.vacuum R)⟫_ℂ

theorem expectation_zero (P : Fin 0 → Op R) : expectation P = 1 := by
  rw [expectation, List.ofFn_zero, List.prod_nil, one_apply_eq_self, GNS.vacuum_normalized]

theorem vacuum_norm (R : WightmanFamily 2) : ‖GNS.vacuum R‖ = 1 := by
  have h := congrArg Complex.re (GNS.vacuum_normalized R)
  rw [show (⟪GNS.vacuum R, GNS.vacuum R⟫_ℂ).re = ‖GNS.vacuum R‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _, Complex.one_re] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])

theorem heat_inner (R : WightmanFamily 2) {t : ℝ} (ht : 0 ≤ t) (x y : GNS.space R) :
    ⟪(timeHeat R).T t x, y⟫_ℂ = ⟪x, (timeHeat R).T t y⟫_ℂ :=
  GNS.Spectrum.heat_inner (positiveSpectrum R Diamond.time time_future) ht x y

theorem heat_bra (R : WightmanFamily 2) {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    ⟪GNS.vacuum R, (timeHeat R).T t x⟫_ℂ = ⟪GNS.vacuum R, x⟫_ℂ := by
  rw [← heat_inner R ht, heat_vacuum R Diamond.time time_future ht]

theorem translation_bra (R : WightmanFamily 2) (v : QFTInfra.Foundation.Point 2)
    (x : GNS.space R) :
    ⟪GNS.vacuum R, GNS.translation R v x⟫_ℂ = ⟪GNS.vacuum R, x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, GNS.adjoint_translation, GNS.translation_vacuum]

variable (P Q : Fin n → Op R) (B : Fin n → GNS.space R → GNS.space R)

theorem compare_vector
    (hnext : ∀ (i : Fin n) (hi : i.val+1 < n) (x : GNS.space R),
      P i (B ⟨i.val+1,hi⟩ x) = B i (Q i x))
    (hend : ∀ (i : Fin n), ¬i.val+1 < n → P i (GNS.vacuum R) = B i (Q i (GNS.vacuum R))) :
    ∀ (i : Fin n), i.val = 0 →
      (List.ofFn P).prod (GNS.vacuum R) = B i ((List.ofFn Q).prod (GNS.vacuum R)) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    intro i hi
    obtain rfl : i = 0 := Fin.ext hi
    rw [List.ofFn_succ, List.ofFn_succ (f := Q), List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp]
    cases n with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, one_apply_eq_self]
      exact hend 0 (by simp)
    | succ n =>
      have he := ih (fun j => P j.succ) (fun j => Q j.succ) (fun j => B j.succ)
        (fun j hj => hnext j.succ (Nat.succ_lt_succ hj))
        (fun j hj => hend j.succ (fun h => hj (Nat.lt_of_succ_lt_succ h))) 0 rfl
      rw [he]
      exact hnext 0 (by simp) _

theorem compare_expectation
    (hnext : ∀ (i : Fin n) (hi : i.val+1 < n) (x : GNS.space R),
      P i (B ⟨i.val+1,hi⟩ x) = B i (Q i x))
    (hend : ∀ (i : Fin n), ¬i.val+1 < n → P i (GNS.vacuum R) = B i (Q i (GNS.vacuum R)))
    (hbra : ∀ i x, ⟪GNS.vacuum R, B i x⟫_ℂ = ⟪GNS.vacuum R, x⟫_ℂ) :
    expectation P = expectation Q := by
  cases n with
  | zero => rw [expectation_zero, expectation_zero]
  | succ n =>
    rw [expectation, compare_vector P Q B hnext hend 0 rfl, hbra, expectation]

end StressTensor.IsingIII.RealTime.Kernel
end
