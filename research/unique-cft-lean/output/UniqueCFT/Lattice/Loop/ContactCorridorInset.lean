module

public import UniqueCFT.Lattice.Loop.ContactCorridor
public import UniqueCFT.Entropy.Curve.Inset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Each channel contracts strictly toward the middle of its radial ray.
The tangent circle lies above the channel. The radial gain from the
contraction more than compensates for the reduced transverse distance.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Real Metric Curve Narrow Reverse Filter
open scoped Topology

variable (p : Board) {o : Bool} {z : ℂ} {s x y : ℝ}

def anchor (o : Bool) := orbit (orient o p.d) p.m

theorem anchor_side (o : Bool) : side p.m (p.anchor o) = 0 := by
  rw [side,anchor,normalFrame,turn,sub_add_cancel,orbit_re,cos_pi_div_two,mul_zero]

theorem anchor_height (o : Bool) : height p.m o (p.anchor o) = p.d := by
  rw [height,← radial_eq,anchor,normalFrame,turn,sub_add_cancel,orbit_im,sin_pi_div_two,mul_one]
  cases o <;> simp [orient]

theorem anchor_margin : 8*p.ρ ≤ p.r := by linarith only [p.range.lower,p.tiny]

theorem anchor_mem (o : Bool) : p.anchor o ∈ p.channel o := by
  have h₁ : p.L+4*p.ρ < p.d := by unfold L; linarith only [p.anchor_margin,p.pos]
  have h₂ : p.d < p.D-3*p.ρ/2 := by unfold D; linarith only [p.anchor_margin,p.pos]
  simp only [channel,mem_ofPred_eq,p.anchor_side,p.anchor_height,abs_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  refine ⟨mul_pos two_pos p.pos,h₂,?_,Or.inl h₁⟩
  apply (sq_lt_sq₀ p.pos.le ?_).mpr <;> unfold D <;> linarith only [p.anchor_margin,p.pos]

private theorem upper_move (hs : 0 < s) (ht : s < 1) (hy : y ≤ p.D-3*p.ρ/2)
    (he : p.ρ^2 ≤ x^2+(p.D-p.ρ-y)^2) :
    p.ρ^2 < (s*x)^2+(p.D-p.ρ-(s*y-(s-1)*p.d))^2 := by
  let g := p.D-p.ρ-y
  let k := p.r-p.ρ
  have hg : p.ρ/2 ≤ g := by unfold g; linarith only [hy]
  have hk : 3*p.ρ < k := by unfold k; linarith only [p.anchor_margin,p.pos]
  have h₁ : p.ρ^2 < g*k := by
    have ha := mul_le_mul_of_nonneg_right hg (by linarith only [hk,p.pos] : 0 ≤ k)
    linarith only [ha,mul_lt_mul_of_pos_left hk (half_pos p.pos),sq_pos_of_pos p.pos]
  have h₂ : p.ρ^2 < k^2 :=
    (sq_lt_sq₀ p.pos.le (by linarith only [hk,p.pos])).mpr (by linarith only [hk,p.pos])
  have hh : p.D-p.ρ-(s*y-(s-1)*p.d) = s*g+(1-s)*k := by
    unfold g k D
    ring
  rw [hh]
  change p.ρ^2 ≤ x^2+g^2 at he
  have hu := sub_pos.mpr ht
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg s),
    mul_lt_mul_of_pos_left h₁ (mul_pos hs hu),mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos hu)]

private theorem lower_move (hs : 0 < s) (ht : s < 1)
    (he : p.L+4*p.ρ ≤ y ∨ x^2+(p.L+12*p.ρ-y)^2 ≤ (10*p.ρ)^2) :
    p.L+4*p.ρ < s*y-(s-1)*p.d ∨
      (s*x)^2+(p.L+12*p.ρ-(s*y-(s-1)*p.d))^2 < (10*p.ρ)^2 := by
  let v := s*y-(s-1)*p.d
  by_cases hv : p.L+4*p.ρ < v
  · exact Or.inl hv
  right
  have ht' : v ≤ p.L+4*p.ρ := le_of_not_gt hv
  have hd : v < p.d := by unfold L at ht'; linarith only [ht',p.anchor_margin,p.pos]
  have hy : y < v := by
    have hg : 0 < s*(v-y) := by
      rw [show s*(v-y) = (1-s)*(p.d-v) by unfold v; ring]
      exact mul_pos (sub_pos.mpr ht) (sub_pos.mpr hd)
    exact sub_pos.mp (pos_of_mul_pos_right hg hs.le)
  have hh := he.resolve_left (hy.trans_le ht').not_ge
  have hx : (s*x)^2 ≤ x^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.le ht.le)
  have hu : (p.L+12*p.ρ-v)^2 < (p.L+12*p.ρ-y)^2 :=
    (sq_lt_sq₀ (by linarith only [ht',p.pos]) (by linarith only [ht',hy,p.pos])).mpr
      (by linarith only [hy])
  exact (add_lt_add_of_le_of_lt hx hu).trans_le hh

theorem channel_move (hs : 0 < s) (ht : s < 1) (hz : z ∈ p.rimmed o) :
    s • z - (s-1) • p.anchor o ∈ p.channel o := by
  have hx : side p.m (s • z - (s-1) • p.anchor o) = s * side p.m z := by
    have ha := p.anchor_side o
    unfold side at *
    rw [map_sub,map_smul,map_smul,Complex.sub_re,Complex.smul_re,Complex.smul_re,
      ha,smul_zero,sub_zero,smul_eq_mul]
  have hy : height p.m o (s • z - (s-1) • p.anchor o) = s * height p.m o z - (s-1)*p.d := by
    have ha := p.anchor_height o
    unfold height at *
    rw [← radial_eq,map_sub,map_smul,map_smul,Complex.sub_im,Complex.smul_im,Complex.smul_im,
      smul_eq_mul,smul_eq_mul,radial_eq,radial_eq]
    conv_rhs => rhs; rhs; rw [← ha]
    cases o <;> simp only [orient,Bool.false_eq_true,ite_true,ite_false]
    ring
  rw [channel,mem_ofPred_eq,hx,hy]
  refine ⟨?_,?_,p.upper_move hs ht hz.2.1 hz.2.2.1,p.lower_move hs ht hz.2.2.2⟩
  · rw [abs_mul,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left hz.1 hs.le).trans_lt
      (mul_lt_of_lt_one_left (mul_pos two_pos p.pos) ht)
  have hh : p.d < p.D-3*p.ρ/2 := by unfold D; linarith only [p.anchor_margin,p.pos]
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr ht),
    mul_le_mul_of_nonneg_left hz.2.1 hs.le]

theorem channel_inset (o : Bool) : Inset (p.channel o) (p.anchor o) := by
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s hs ht z hz
  exact p.channel_move ht hs (p.channel_closure o hz)

theorem rimmed_eq (o : Bool) : p.rimmed o = closure (p.channel o) := by
  refine Subset.antisymm ?_ (p.channel_closure o)
  intro z hz
  have ht : Tendsto (fun s : ℝ => s • z - (s-1) • p.anchor o) (𝓝[<] 1) (𝓝 z) := by
    have he : Continuous (fun s : ℝ => s • z - (s-1) • p.anchor o) := by fun_prop
    exact (he.tendsto' 1 z (by simp)).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s hs hp
  exact p.channel_move hp hs hz

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
