module

public import UniqueCFT.Geometry.Pulse.RailLip
public import UniqueCFT.Geometry.Pulse.RailCap
public import UniqueCFT.Geometry.Pulse.RailTail
import Mathlib.Tactic.Linarith

/-! An auxiliary pair with a raised upper profile. In the coordinates
of the lower rail its lower wedge and two tails cover the distant
half-plane away from one horizontal seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Wedge Set Filter

variable {a L : ℝ}

/-- A tent with unit slopes bounds the original lower profile on the
entire axis after undoing the two translations. -/
theorem remote_majorant (i : Rails a L) :
    ∃ d : ℝ, 0 < d ∧ ∃ j : GuardedPair a (L+d+d),
      ∀ x, i.k x ≤ a + j.val.g (x+d) := by
  obtain ⟨C,hC,h⟩ := i.k_bound
  let d := C+1
  have hd : 0 < d := by unfold d; linarith
  let M := L+d+d
  let f := fun x : ℝ => max 0 (min (x-1) (M-1-x))
  have hl (x y : ℝ) : |f x - f y| ≤ |x-y| := by
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le (by simp)
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, abs_sub_comm y x, max_self]
  have hf : Layer.Profile M f := by
    refine ⟨⟨1,fun x y => by simpa using hl x y⟩,1,one_pos,fun x hx => max_eq_left ?_⟩
    rcases hx with h₁ | h₁
    · exact min_le_of_left_le (sub_nonpos.mpr h₁)
    exact min_le_of_right_le (sub_nonpos.mpr h₁)
  have hk := (Layer.Lip.const a).add hf.lip
  have hm : 0 ≤ M := add_nonneg (add_nonneg i.length hd.le) hd.le
  have hg (x y : ℝ) : a/2 ≤ (a+f y) - f x + (x-y)^2/a := by
    have hs : |x-y| - a/2 ≤ (x-y)^2/a := by
      rw [le_div_iff₀ i.pos]
      linarith only [sq_nonneg (|x-y| - a), sq_abs (x-y), sq_nonneg (x-y)]
    linarith only [hs,(le_abs_self _).trans (hl x y)]
  let j : Rails a M :=
    ⟨f,fun y => a+f y, i.pos, hm, hf.lip.continuous, hk.continuous, fun _ => hf.out,
      fun x hx => by rw [hf.out hx,add_zero], a/2, half_pos i.pos, hg⟩
  have hj : j.Guarded := by
    obtain ⟨ε,hε,he⟩ := hf.near
    exact ⟨hf.lip,hk,ε,hε,fun x hx => ⟨he x hx,by change a+f x = a; rw [he x hx,add_zero]⟩⟩
  refine ⟨d,hd,⟨j,hj⟩,fun x => ?_⟩
  change i.k x ≤ a + f (x+d)
  by_cases hx : x ∈ Ioo 0 L
  · have hu : C ≤ f (x+d) := by
      apply le_max_of_le_right
      apply le_min <;> simp only [M,d] <;> linarith only [hx.1,hx.2]
    linarith only [h x,hu]
  rw [i.k_out _ hx]
  exact le_add_of_nonneg_right (le_max_left _ _)

/-- The index is independent of the point at which density is
requested. The exceptional horizontal line will be removed by the net. -/
theorem remote_plane_cover (j : Rails a L) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, ∀ z ∈ remoteWindow a n, z.im ≠ a+a →
      plane ⟨z.re+d,z.im-a⟩ ∈ j.lower ∪ tails a L := by
  obtain ⟨m,hm⟩ := j.eventually_remote_inside.exists
  obtain ⟨n,hn⟩ := exists_nat_gt ((m : ℝ) + L + d + a)
  have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hL := j.length
  have ha := j.pos
  refine ⟨n,fun z hz he => ?_⟩
  have hq := sub_pos.mpr hz.1
  rcases he.lt_or_gt with ht | ht
  · right
    change (⟨z.re+d,z.im-a⟩ : ℂ) ∈ plane ⁻¹' develop (tailWindow a L)
    rw [plane_develop]
    have hu : z.im-a < a := by linarith only [ht]
    refine ⟨hq,hu,?_⟩
    have hc : capWidth a (z.im-a) ≤ a := by
      rw [capWidth,Real.sqrt_le_iff]
      exact ⟨ha.le,by linarith only [sq_nonneg (z.im-a-a/2),sq_nonneg a]⟩
    have hx := hz.2.resolve_right (by linarith only [hn,hm',hL,hd,ht])
    rcases lt_abs.mp hx with hx | hx
    · exact Or.inr (show L + capWidth a (z.im-a) < z.re+d by linarith)
    exact Or.inl (show z.re+d < -capWidth a (z.im-a) by linarith)
  left
  apply hm
  change (⟨z.re+d,z.im-a⟩ : ℂ) ∈ plane ⁻¹' develop (remoteWindow a m)
  rw [plane_develop]
  refine ⟨show a < z.im-a by linarith only [ht],?_⟩
  rcases hz.2 with hx | hx
  · left
    change (m : ℝ) < |z.re+d|
    rw [lt_abs]
    rcases lt_abs.mp hx with h | h
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  exact Or.inr (show a+m < z.im-a by linarith)

end UniqueCFT.Geometry.Pulse.Rails
end
