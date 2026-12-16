module

public import UniqueCFT.Analysis.Rigidity.Profile.WindowBound
public import UniqueCFT.Analysis.Quadrature.Far
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform quadrature of a weighted separated kernel in the
extra mark. Any fixed power of the mesh can be gained provided
the separation, measured in lattice units, grows by a power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory
open scoped ContDiff

private theorem power_bound {H ε E : ℝ} (hH : 1 ≤ H) (he : 0 < ε) (hE : 0 ≤ E)
    (A Q p d : ℕ) (hl : H ≤ (H * ε)^d) :
    let m := A*3+Q+A*Q
    let q := d*(m+p+1)
    2187 * (H^A)^3 * (H⁻¹)^q * (E * (H^Q * (2*H^A)^Q) / ε^q) ≤
      (2187*E*2^Q) / H^p := by
  intro m q
  have hp := zero_lt_one.trans_le hH
  have hq : H^m * H^p ≤ (H * ε)^q := by
    rw [←pow_add,show q = d*(m+p+1) from rfl,pow_mul]
    exact (pow_le_pow_right₀ hH (Nat.le_succ _)).trans (pow_le_pow_left₀ hp.le hl _)
  calc
    _ = ((2187*E*2^Q) * H^m) / (H*ε)^q := by
      rw [show H^m = (H^A)^3 * H^Q * (H^A)^Q from by
        unfold m; rw [pow_add,pow_add,pow_mul,pow_mul],mul_pow,mul_pow,inv_pow]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left hq (by positivity)

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V}
    {f : Grid ι → V} {L : ℝ}

theorem Scheme.integral (h : Scheme b δ C f) (hs : Stable δ L)
    (A d p : ℕ) (hd : 0 < d) (B : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n (ε : ℝ) (v : Vector → Point ι) (g : Vector → ℝ),
      0 < ε → (b:ℝ)^n ≤ ((b:ℝ)^n * ε)^d → Window δ v g B ε (((b:ℝ)^n)^A) →
      ‖(((b:ℝ)^n)^3)⁻¹ • (∑' z : Grid (Fin 3),
          g (site b n z) • kernel b C f (v (site b n z))) -
        ∫ x, g x • kernel b C f (v x)‖ ≤ K / ((b:ℝ)^n)^p := by
  obtain ⟨Q,E,hE,hQ⟩ := h.window_bound hs B
  let q := d * (A*3+Q+A*Q+p+1)
  have hq : 1 ≤ q := Nat.mul_pos hd (Nat.succ_pos _)
  have hq' := hE q
  refine ⟨2187*E q*2^Q,by positivity,?_⟩
  intro n ε v g he hε w
  have hm : 1 ≤ (b:ℝ)^n := one_le_pow₀ (base_one h.base).le
  have hp := zero_lt_one.trans_le hm
  have hr := one_le_pow₀ (n := A) hm
  have hw : 1 ≤ (b:ℝ)^n * ε :=
    le_of_pow_le_pow_left₀ hd.ne' (by positivity) (by rw [one_pow]; exact hm.trans hε)
  have ha (x : Vector) (hx : ((b:ℝ)^n)^A < ‖x‖) : g x • kernel b C f (v x) = 0 := by
    have hz : g x = 0 := not_ne_iff.mp fun h' => hx.not_ge (w.support x h').1
    rw [hz,zero_smul]
  have hb : 0 < b^n := pow_pos (by have := h.base; omega) _
  have hi := Quadrature.far hb hq hr (w.continuous_weight h he) ha
    (fun x i => (w.smooth_weight h he x i).of_le (by simp)) (hQ n ε _ v g he hr hw w q)
  rw [Nat.cast_pow] at hi
  exact hi.trans (power_bound hm he hq' A Q p d hε)

end UniqueCFT.Rigidity.Profile
end
