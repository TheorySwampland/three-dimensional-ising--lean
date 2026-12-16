module

public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorWindow

/-! Approximation by the integrated continuum kernels, with arbitrary
moving lattice positions, scale offsets and inner cutoff radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory Filter
open scoped Topology

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : τ → Type*} [∀ e, NormedAddCommGroup (V e)] [∀ e, NormedSpace ℝ (V e)]
    [∀ e, CompleteSpace (V e)] {b d A : ℕ} {χ ζ : Vector → ℝ} {r s : ℝ}
    {C : ∀ e, V e ≃L[ℝ] V e} {f : ∀ e, Grid (Option ι × Fin 3) → V e}
    {D : Finset τ} {c M : τ → ℝ} {L : ∀ e, ℕ → V e →L[ℝ] ℝ}
    {y : ℕ → Grid (ι × Fin 3)} {ε N : ℕ → ℝ} {k : ℕ → ℕ}

theorem exterior_sequence
    (h : ∀ e ∈ D, Scheme b (separation (Option ι)) (C e) (f e))
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hb : 2 ≤ b) (ha : 0 < A) (hd : 0 < d)
    (hc : ∀ e ∈ D, 0 < c e) (hm : ∀ e ∈ D, 0 ≤ M e)
    (ho : ∀ e ∈ D, ∃ q m, |q| ≤ 1 ∧ Ward.Order q m (fun j => ((b:ℝ)^j)^3 • L e j))
    (hk : Tendsto k atTop atTop)
    (hp : ∀ᶠ n in atTop,
      let x := site b (k n) (y n)
      let H := (b:ℝ)^(k n)
      0 < ε n ∧ H ≤ (H*ε n)^d ∧ ‖x‖ + r*ε n ≤ H ∧
      (r+1)*ε n ≤ (separation ι).val x)
    (ht : ∀ᶠ n in atTop, ∀ e ∈ D, ∀ z, ((b:ℝ)^(k n))^A < ‖z‖ →
      ‖kernel b (C e) (f e) (extend (site b (k n) (y n)) z)‖ ≤ M e / ‖z‖^(3+c e))
    (F : τ → ℕ → Grid (Fin 3) → ℝ)
    (hF : ∀ᶠ n in atTop, ∀ e ∈ D, ∀ z, F e n z =
      L e (k n) (normalized (C e) (f e) (k n) (extendGrid (y n) z)))
    (hr : Tendsto (fun n => N n - ∑ e ∈ D, ∑' z : Grid (Fin 3),
      truncate χ ζ (site b (k n) (y n)) (ε n) (((b:ℝ)^(k n))^A) (site b (k n) z) * F e n z)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      let x := site b (k n) (y n)
      let H := (b:ℝ)^(k n)
      N n - ∑ e ∈ D, (H^3 • L e (k n)) (∫ z, exterior χ x (ε n) z •
        kernel b (C e) (f e) (extend x z))) atTop (𝓝 0) := by
  obtain ⟨K,J,_,he⟩ := exterior_family h hχ hζ (A+1) d 1 hd hc
  have hh (e) (hD : e ∈ D) :
      Tendsto (fun n =>
        let H := (b:ℝ)^(k n)
        H^3 * ‖L e (k n)‖ * (K e/H^1 + J e*M e/(H^A)^(c e))) atTop (𝓝 0) := by
    obtain ⟨q,m,hq,hu⟩ := ho e hD
    exact linear_error hb ha hk (hc e hD) hq hu (K e) (J e*M e)
  have ht' := hr.norm.add (tendsto_finsetSum D hh)
  rw [norm_zero,Finset.sum_const_zero,zero_add] at ht'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht'
  filter_upwards [exterior_window hχ hb ha hk s hp,ht,hF] with n hw hn hf
  obtain ⟨hn',_,_,_,hε,hs,h₀,h₁,hx,hv⟩ := hw
  rw [Real.norm_eq_abs]
  exact (he (k n) hn' (y n) (ε n) _ hε hs h₀ h₁ hx hv M hm hn
    (fun e => L e (k n)) (fun e => F e n) hf).2 _ _ (Real.norm_eq_abs _).symm.le

end UniqueCFT.Rigidity.Profile
end
