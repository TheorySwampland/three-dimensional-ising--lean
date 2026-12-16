module

public import IsingI.WireBound.Field
public import IsingI.Wired.Basic
import IsingI.Shell.Test
import IsingI.Shell.Pressure

/-!
# A uniformly small shell around a wired box

If every test radius fails, each supplies a positive field on a large
set of reflected points. Choose the radii with a fixed dilation that
halves the square root of the density. The resulting pressure gain grows
linearly in the number of tests, but the separator cost depends only on
the original arm bound.
-/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid BoxHit Filter WireBound

/-- Accumulate finitely many unsuccessful tests, each in a common tail
of the directed set of free domains. No size restriction on the original
domain T is needed. -/
private theorem failed_budget (ν : CriticalState) {T : Finset Site} {o : Site}
    {r d : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    (hhalf : ∀ u : ℕ, 0 < u →
      2 * Real.sqrt (density ν (16 * (d * u))) ≤ Real.sqrt (density ν u))
    {ε t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hbad : ∀ s : ℕ, r < s → s ≤ (16*d)^n * r →
      ∃ x : Site, latticeRadius (x-o) = s ∧ ε * Real.sqrt (density ν s) < mag t T o r x) :
    ∀ᶠ U : Finset Site in atTop, ∃ f : ↥U → ℝ,
      Budget (Harnack.coupling (graph U)) (boxField t U o r)
        {i : ↥U | latticeRadius (i.val-o) ≤ 3*r} rowCost ε (Real.sqrt (density ν r))
          (Real.sqrt (density ν ((16*d)^n * r))) n f := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact Eventually.of_forall fun _ => ⟨0, Budget.zero _ _ _ _ _ _⟩
  | succ n ih =>
    let u := (16*d)^n * r
    have hu : r ≤ u := Nat.le_mul_of_pos_left r (by positivity)
    have hdu : u ≤ d * u := Nat.le_mul_of_pos_left u hd
    have he : (16*d)^(n+1) * r = 16 * (d * u) := by
      rw [pow_succ', mul_assoc, mul_assoc]
    rw [he] at hbad ⊢
    obtain ⟨x, hx, hhigh⟩ := hbad _ (by omega : r < 16 * (d*u)) le_rfl
    have hnew := test ν ht (by omega : 0 < d*u) (hu.trans hdu) hx hhigh.le
    have hold := ih fun s hs hs' => hbad s hs (hs'.trans (show u ≤ 16 * (d*u) by omega))
    filter_upwards [hold, hnew] with U hU hU'
    obtain ⟨f, hf⟩ := hU
    obtain ⟨g, hg⟩ := hU'
    exact ⟨f+g, hf.add rowCost_pos.le (hhalf u (hr.trans_le hu)) hg⟩

/-- The shell multiplier and the cutoff are independent of the strength
of the nonnegative box field and of the exterior finite geometry. -/
theorem goodShell (ν : CriticalState) (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ k R : ℕ, 1 ≤ k ∧ ∀ r ≥ R, wiredArm r ≤ K * Real.sqrt (density ν r) →
      ∀ t : ℝ, 0 ≤ t → GoodShell ν (mag t) r k ε := by
  obtain ⟨d, hd, hhalf⟩ := exists_dilation ν
  obtain ⟨R, C, hcap⟩ := pressure_cap ν K hK
  have hA := rowCost_pos
  let a := min 1 (ε / (6 * rowCost))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left _ _
  have hsmall : 6 * rowCost * a ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a * ε / 2))
  have hd' : 0 < d := hd
  refine ⟨(16*d)^n, R+1, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro r hr hw t ht T o _
  by_contra! hbad
  have hfail := failed_budget (T := T) (o := o) ν (by omega : 0 < r) hd hhalf ht n
    (fun s hs hs' => hbad s hs hs')
  obtain ⟨U, hc, f, hf⟩ := ((hcap r (by omega) hw o t ht).and hfail).exists
  exact ((div_lt_iff₀ (by positivity)).mp hn).not_ge
    (hc.count hf (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ha.le ha' hsmall)

end IsingI.Shell
end
