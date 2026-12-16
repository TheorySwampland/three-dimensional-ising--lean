module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Tight
public import UniqueCFT.Lattice.Curve.OuterReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The new edges of each tightened wing are arcs of displaced circles.
Inside the half-width the original edges are unchanged.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Curve Narrow

variable (p : Track) {i : Bool} {z : ℂ} {A B : Set ℂ}

private theorem covered_union (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A ∪ B)) :=
  (ha.union hb).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

private theorem covered_inter (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A ∩ B)) :=
  (ha.union hb).mono ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

def displaced (i j : Bool) := Vertical.focus p j - Complex.mk (orient i (p.ρ/2)) 0

theorem displaced_sq (i j : Bool) (z : ℂ) :
    dist z (p.displaced i j)^2 =
      dist z (Vertical.focus p j)^2 + p.ρ*(orient i z.re-p.ρ/2) + 3*p.ρ^2/4 := by
  simp only [displaced,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  have hx : (Vertical.focus p j).re = 0 := by
    cases j <;> simp [Vertical.focus,Anchor.pole]
  rw [hx]
  cases i <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true] <;> ring

def loose (j : Bool) := {z : ℂ | Vertical.radius p j ^ 2 <
  dist z (Vertical.focus p j)^2 + p.ρ*max 0 (|z.re|-p.ρ/2)}

theorem loose_open (j : Bool) : IsOpen (p.loose j) :=
  isOpen_lt continuous_const (((continuous_id'.dist continuous_const).pow 2).add
    (continuous_const.mul (continuous_const.max (Complex.continuous_re.abs.sub continuous_const))))

theorem loose_cover (j : Bool) : CurveCover (frontier (p.loose j)) := by
  let R := Vertical.radius p j ^ 2 + 3*p.ρ^2/4
  have hp : 0 ≤ R := by unfold R; positivity
  apply ((CurveCover.sphere (Vertical.focus p j) (Vertical.radius p j)).union
    ((CurveCover.sphere (p.displaced false j) (Real.sqrt R)).union
      (CurveCover.sphere (p.displaced true j) (Real.sqrt R)))).mono
  intro z hz
  have he : Vertical.radius p j ^ 2 =
      dist z (Vertical.focus p j)^2 + p.ρ*max 0 (|z.re|-p.ρ/2) :=
    frontier_lt_subset_eq continuous_const
      (((continuous_id'.dist continuous_const).pow 2).add
        (continuous_const.mul (continuous_const.max (Complex.continuous_re.abs.sub continuous_const)))) hz
  rcases le_total |z.re| (p.ρ/2) with hx|hx
  · rw [max_eq_left (sub_nonpos.mpr hx),mul_zero,add_zero] at he
    exact Or.inl (mem_sphere.mpr ((sq_eq_sq₀ (Vertical.radius_pos p j).le dist_nonneg).mp he).symm)
  rw [max_eq_right (sub_nonneg.mpr hx)] at he
  have hh (i : Bool) (hi : orient i z.re = |z.re|) :
      z ∈ sphere (p.displaced i j) (Real.sqrt R) := by
    rw [mem_sphere,← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp,p.displaced_sq,hi,
      ← he]
  right
  rcases le_total 0 z.re with ha|ha
  · exact Or.inl (hh false (abs_of_nonneg ha).symm)
  exact Or.inr (hh true (abs_of_nonpos ha).symm)

theorem tight_cover (i : Bool) : CurveCover (frontier (p.tight i)) := by
  have he : p.tight i = p.flank i ∩ (p.loose false ∩ p.loose true) := by
    ext
    simp only [tight,loose,mem_inter_iff,mem_ofPred_eq,Bool.forall_bool]
  rw [he]
  exact covered_inter (p.flank_cover i) (covered_inter (p.loose_cover _) (p.loose_cover _))

theorem tight_bounded (i : Bool) : Bornology.IsBounded (p.tight i) :=
  isBounded_iff_forall_norm_le.mpr ⟨6*p.ρ,fun _ hz => p.flank_bound i hz.1⟩

theorem core_off : OffSeam p.core (interior p.core) :=
  ⟨_,p.core_cover,fun _ hz =>
    ⟨fun he => by_contra fun hn => hz ⟨subset_closure he,hn⟩,fun he => interior_subset he⟩⟩

theorem tight_off (i : Bool) : OffSeam (p.tight i) (interior (p.tight i)) :=
  ⟨_,p.tight_cover i,fun _ hz =>
    ⟨fun he => by_contra fun hn => hz ⟨subset_closure he,hn⟩,fun he => interior_subset he⟩⟩

theorem tight_vertical : Vertical p p.core (p.tight false) (p.tight true) := by
  have hi : p.tight false ∪ p.core ∪ p.tight true ⊆ p.trial :=
    union_subset_union (union_subset_union (p.tight_sub _) Subset.rfl) (p.tight_sub _)
  refine ⟨p.vertical.left.mono_left (p.tight_sub _),p.vertical.right.mono_left (p.tight_sub _),
    p.vertical.gap.mono (p.tight_sub _) (p.tight_sub _),p.core_cover,p.tight_cover _,p.tight_cover _,
    fun _ hz => p.vertical.bound _ (closure_mono hi hz),?_,fun _ hz => p.vertical.inlet _ hz.1,
    fun _ hz => p.vertical.outlet _ hz.1,
    fun _ hz => p.vertical.activity _ (union_subset_union (p.tight_sub _) (p.tight_sub _) hz)⟩
  intro z hz
  rw [← p.vertical.locality z hz]
  refine ⟨fun hh => closure_mono hi hh,fun hh => ?_⟩
  have ho : IsOpen {w : ℂ | |w.re| < p.ρ/2} :=
    isOpen_lt Complex.continuous_re.abs continuous_const
  have hs : {w : ℂ | |w.re| < p.ρ/2} ∩ p.trial ⊆ p.tight false ∪ p.core ∪ p.tight true := by
    rintro w ⟨hx,(hw|hw)|hw⟩
    · exact Or.inl (Or.inl (p.tight_center _ hw hx))
    · exact Or.inl (Or.inr hw)
    exact Or.inr (p.tight_center _ hw hx)
  exact closure_mono hs (ho.inter_closure ⟨by rw [mem_ofPred_eq]; linarith only [hz,p.size],hh⟩)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
