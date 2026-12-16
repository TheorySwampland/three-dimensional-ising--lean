module

public import UniqueCFT.Lattice.Loop.ContactTight
public import UniqueCFT.Lattice.Loop.ContactBridge
import Mathlib.Tactic.Linarith

/-!
The shorter inner wings still contain the entire guarded cut. At an
endpoint in the transverse strip the linear allowance is at least
half the squared bridge radius. This covers the squared-distance loss
throughout the two-margin guard.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve

variable (p : Board) {z w : ℂ} {o i : Bool}

theorem retained_circle (he : z ∈ p.E) (hi : p.innerBand o z) (b : Bool) :
    Reverse.radius p.L p.ρ b ^ 2 <
      side p.m z ^ 2 + Reverse.high p.m p.L p.ρ o b z ^ 2 := by
  cases b
  · change p.L^2 < side p.m z ^ 2 + height p.m o z ^ 2
    rw [height_sq]
    exact (sq_lt_sq₀ (by linarith only [p.lower]) (norm_nonneg _)).mpr
      (p.track.band z he).1
  simp only [Reverse.radius,Reverse.high,ite_true,sub_sq_comm (p.L+12*p.ρ)]
  exact hi.2

theorem inner_tight (he : z ∈ p.E) (hi : p.innerBand o z)
    (hz : z ∈ innerPiece p.m p.L p.ρ o i) : z ∈ tightPiece p.m p.L p.ρ o i := by
  refine ⟨hz,fun b => (p.retained_circle he hi b).trans_le ?_⟩
  exact le_add_of_nonneg_right (mul_nonneg p.pos.le (sub_nonneg.mpr hz.1.le))

private theorem allowance {D ρ a x : ℝ} (hp : 0 < ρ)
    (hl : 8*ρ ≤ D) (hu : D ≤ 12) (ht : 32*(ρ^2/200) ≤ ρ)
    (hx : ρ < x) (ha : D - 2*(ρ^2/200) < a) :
    D^2 < a^2 + ρ*(x-ρ/2) := by
  have hs := pow_le_pow_left₀
    (by linarith only [hl,ht,hp] : 0 ≤ D-2*(ρ^2/200)) ha.le 2
  linarith only [hs,mul_le_mul_of_nonneg_right hu (sq_nonneg ρ),
    mul_lt_mul_of_pos_left hx hp,sq_nonneg (ρ^2),sq_nonneg ρ]

theorem guard_tight (he : z ∈ p.E) (hi : p.innerBand o z)
    (hd : dist w z < 2*p.δ) (hx : p.ρ < orient i (side p.m w))
    (hw : w ∈ innerPiece p.m p.L p.ρ o i) : w ∈ tightPiece p.m p.L p.ρ o i := by
  refine ⟨hw,fun b => ?_⟩
  let D := Reverse.radius p.L p.ρ b
  let f := Reverse.localFrame p.m p.L p.ρ D o b
  have hl : 8*p.ρ ≤ D := by
    cases b
    · exact p.small_inner
    change 8*p.ρ ≤ 10*p.ρ
    linarith only [p.pos]
  have hu : D ≤ 12 := by
    cases b
    · exact p.lower_le
    change 10*p.ρ ≤ 12
    linarith only [p.tiny]
  have hf (v : ℂ) : ‖f v‖^2 = side p.m v ^ 2 + Reverse.high p.m p.L p.ρ o b v ^ 2 := by
    simp only [f,D,Reverse.frame_sq,sub_self,sub_zero]
  have hv : D < ‖f z‖ := by
    rw [← sq_lt_sq₀ (by linarith only [hl,p.pos] : 0 ≤ D) (norm_nonneg _),hf]
    exact p.retained_circle he hi b
  have his : Isometry f := frame_isometry _ _
  have hg := dist_triangle_left (f z) 0 (f w)
  rw [dist_zero_right,dist_zero_right,his.dist_eq] at hg
  rw [← hf]
  exact allowance p.pos hl hu p.thin hx
    (by change D - 2*p.δ < ‖f w‖; linarith only [hv,hg,hd])

def refined (i : Bool) (k : ℕ) :=
  if inward k then tightPiece p.m p.L p.ρ (reverseRay k) i
  else outerPiece p.m p.D p.ρ (reverseRay k) i

def tightRail : LineCut := {p.rail with piece := p.refined}

theorem refined_sub (i : Bool) (k : ℕ) : p.refined i k ⊆ p.piece i k := by
  unfold refined piece
  split
  · exact tight_sub _ _ _ _ _
  exact Subset.rfl

theorem tight_end (ho : p.active o)
    (hz : z ∈ outerPiece p.m p.D p.ρ o i ∨ z ∈ tightPiece p.m p.L p.ρ o i) :
    z ∈ p.tightRail.ends i := by
  rcases hz with hz|hz
  · obtain ⟨k,hk,he,hf⟩ := p.ray_index ho false
    refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
    change z ∈ p.refined i k
    simpa only [refined,hf,he,Bool.false_eq_true,ite_false] using hz
  obtain ⟨k,hk,he,hf⟩ := p.ray_index ho true
  refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
  change z ∈ p.refined i k
  simpa only [refined,hf,he,ite_true] using hz

theorem refined_collect (i : Bool) (k : ℕ) :
    collect (p.refined i) k ⊆ collect (p.piece i) k := by
  intro z hz
  obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨j,hj,p.refined_sub i j he⟩

theorem refined_groups (k : ℕ) (hk : k < p.count) :
    p.tightRail.gate.separated (p.tightRail.gate.group k) (p.tightRail.gate.before k) := by
  have h₁ : p.tightRail.gate.group k ⊆ p.rail.gate.group k :=
    union_subset_union (union_subset_union (p.refined_sub _ _) Subset.rfl) (p.refined_sub _ _)
  have h₂ : p.tightRail.gate.before k ⊆ p.rail.gate.before k :=
    union_subset_union (union_subset_union (p.refined_collect _ _) Subset.rfl) (p.refined_collect _ _)
  rcases p.groups k hk with h|h
  · exact Or.inl fun x hx hs => ⟨(h x (h₁ hx) hs).1,
      fun y hy => (h x (h₁ hx) hs).2 y (h₂ hy)⟩
  exact Or.inr fun x hx hs => ⟨(h x (h₂ hx) hs).1,
    fun y hy => (h x (h₂ hx) hs).2 y (h₁ hy)⟩

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
