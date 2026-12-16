module

public import UniqueCFT.Entropy.Collar.Radial
public import UniqueCFT.Lattice.Loop.ContactGate
public import UniqueCFT.Lattice.Curve.Decomposition
import Mathlib.Tactic.Linarith

/-! The two local contacts lie at opposite ends of the folded axis.
Opening the inner disk leaves a single narrow annulus to either side
of the supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Sweep Entropy.Sweep.Curve Set Metric

def side (k : ℕ) : Bool := decide (1 ≤ k)

theorem collect_side (F : Bool → Set ℂ) :
    collect (fun k => F (side k)) 2 = F false ∪ F true := by
  ext z
  simp only [collect,mem_iUnion,mem_union]
  constructor
  · rintro ⟨k,_,h⟩
    cases he : side k
    · exact .inl (he ▸ h)
    exact .inr (he ▸ h)
  rintro (h|h)
  · exact ⟨0,by decide,h⟩
  exact ⟨1,by decide,h⟩

def pair (r t u ρ : ℝ) := pad r t u ρ false ∪ pad r t u ρ true

def hole (r t u ρ : ℝ) := closedBall (0:ℂ) (r-ρ) \ pair r t u ρ

def rim (r t u ρ : ℝ) :=
  sphere (anchor r t u ρ false) ρ ∪ sphere (anchor r t u ρ true) ρ

variable {s r t η u ρ δ : ℝ} {z : ℂ} {i j : Bool}

theorem pair_mem (hz : z ∈ pad r t u ρ j) : z ∈ pair r t u ρ := by
  cases j
  · exact .inl hz
  exact .inr hz

theorem rim_mem (hz : dist z (anchor r t u ρ j) = ρ) : z ∈ rim r t u ρ := by
  cases j
  · exact .inl (mem_sphere.mpr hz)
  exact .inr (mem_sphere.mpr hz)

def Sector.piece (g : Sector t u) (r ρ : ℝ) (i j : Bool) : Set ℂ :=
  g.go r ρ j ⁻¹' (if i then rightArm ρ (3*ρ) else leftArm ρ (3*ρ))

namespace Size
variable (g : Size s r t η u ρ δ)

def plan : LineCut where
  B := base s r t η
  U := Band.openWing s r t η false
  V := Band.openWing s r t η true
  hole := hole r t u ρ
  x := across t u
  count := 2
  base k := pad r t u ρ (side k)
  piece i k := g.piece r ρ i (side k)
  seam := rim r t u ρ
  ρ := ρ
  δ := δ/2
  R := 2*r
  positive := half_pos g.gap_pos
  radius := mul_pos zero_lt_two g.pos
  small := by linarith only [g.buffer_small,g.gap_pos]
  lip := g.lip

theorem pair_eq : g.plan.joint = pair r t u ρ :=
  collect_side (pad r t u ρ)

theorem ends_eq (i : Bool) :
    g.plan.ends i = g.piece r ρ i false ∪ g.piece r ρ i true :=
  collect_side (g.piece r ρ i)

theorem ends_mem (hz : z ∈ g.piece r ρ i j) : z ∈ g.plan.ends i := by
  rw [g.ends_eq]
  cases j
  · exact .inl hz
  exact .inr hz

theorem ends_rect (hf : faces j z) (hx : 0 < orient i (across t u z))
    (hu : orient i (across t u z) < 3*ρ)
    (hy : |along t u z-(r-ρ)| < ρ) (hd : ρ ≤ dist z (anchor r t u ρ j)) :
    z ∈ g.plan.ends i ∪ g.plan.seam := by
  rcases hd.eq_or_lt with he|he
  · exact .inr (rim_mem he.symm)
  refine .inl (g.ends_mem (j := j) ?_)
  have hm : g.go r ρ j z ∉ closedBall 0 ρ := by
    rwa [mem_closedBall,dist_zero_right,g.go_norm,not_le]
  rw [Sector.piece,mem_preimage]
  cases i
  · refine ⟨strip_subset_tube _ _ _ ?_,hm⟩
    rw [mem_strip,g.go_re r ρ hf,g.go_im r ρ hf]
    exact ⟨hy,neg_lt_neg hu,neg_neg_of_pos hx⟩
  refine ⟨strip_subset_tube _ _ _ ?_,hm⟩
  rw [mem_strip,g.go_re r ρ hf,g.go_im r ρ hf]
  exact ⟨hy,hx,hu⟩

theorem joint_base : g.plan.joint ⊆ g.plan.B \ g.plan.hole := by
  rw [g.pair_eq]
  intro z hz
  exact ⟨hz.elim g.pad_base g.pad_base,fun he => he.2 hz⟩

theorem joint_narrow {z : ℂ} (hz : z ∈ g.plan.joint) : |across t u z| < ρ := by
  rw [g.pair_eq] at hz
  exact hz.elim g.pad_across g.pad_across

theorem upper (hz : z ∈ g.plan.support) : ‖z‖ < r := by
  rw [← dist_zero_right (a := z)]
  rcases hz with (hz|hz)|hz
  · exact hz.1
  · exact hz.1
  exact g.base_ball hz.1

theorem lower (hz : z ∈ g.plan.support) (hj : z ∉ g.plan.joint) : r-ρ < ‖z‖ := by
  rcases hz with (hz|hz)|hz
  · have hh := (mem_shell.mp (openWing_subset _ hz).1).2
    linarith only [g.depth,g.gap_pos,hh]
  · have hh := (mem_shell.mp (openWing_subset _ hz).1).2
    linarith only [g.depth,g.gap_pos,hh]
  rw [g.pair_eq] at hj
  exact lt_of_not_ge fun hh => hz.2 ⟨by rwa [mem_closedBall,dist_zero_right],hj⟩

end Size
end UniqueCFT.Geometry.Collar.Band
end
