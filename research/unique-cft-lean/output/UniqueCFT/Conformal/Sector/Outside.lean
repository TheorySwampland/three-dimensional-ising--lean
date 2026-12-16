module

public import UniqueCFT.Geometry.Sector.OutsideLimit
public import UniqueCFT.Conformal.Modular.Sector.Exhaustion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The modular ratio identity survives when the minimum of the
quadratic roof decreases to zero. The limiting exterior is open because
the original profiles have a common strictly positive lower bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.Sector.Outward Geometry.RayCut
open UniqueCFT.Modular.Inclusion Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) {c d z r : ℝ} {F A B : Profile}

theorem reverse_standard (hc : 0 < c) (hf : Continuous F)
    (hb : ∀ y, F y ∈ Icc c d) (z : ℝ) :
    StandardAt (G.net.alg (cone (reverse z F))) G.vacuum := by
  have hd := hc.trans_le ((hb z).1.trans (hb z).2)
  have hi := (fit hc z 1 hf hb).nonempty one_pos hd
  have hn : (cone (reverse z F)).Nonempty := hi.mono (raised_subset zero_le_one)
  let U := {p : Point | 0 < p.1 ∧ c⁻¹ < p.2.2}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hu : U.Nonempty := ⟨(1,0,c⁻¹+1),one_pos,lt_add_one _⟩
  have hs : G.net.alg U ≤ (G.net.alg (cone (reverse z F))).commutant := by
    apply G.locality _ _ (isOpen_cone _) ho
    intro p hp q hq
    have hd' : 0 - p.1 > 0 := cone_depth hp
    have hv := reverse_vertical hc hb hp
    exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg
      (sub_neg.mpr ((sub_pos.mp hd').trans hq.1)) (sub_neg.mpr (hv.trans hq.2))) (sq_nonneg _)
  refine ⟨G.cyclic _ (isOpen_cone _) hn,fun x => closure_mono ?_ (G.cyclic _ ho hu x)⟩
  rintro _ ⟨Y,rfl⟩
  exact ⟨⟨_,hs Y.property⟩,rfl⟩

private def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

private theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem raised_union (hc : 0 < c) (hf : Continuous F)
    (hb : ∀ y, F y ∈ Icc c d) (hz : F z = d) :
    cone (reverse z F) = ⋃ n, sector (raised z (step n) F) d⁻¹ := by
  refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun n => raised_subset (step_pos n).le)
  obtain ⟨ε,he,hp'⟩ := raised_exhaust hc hf hb hz hp
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).exists
  exact mem_iUnion.mpr ⟨n,sector_anti (raised_anti z F (show step n ≤ ε from le_of_lt hn)) _ hp'⟩

private theorem raised_limit (hc : 0 < c) (hf : Continuous F)
    (hb : ∀ y, F y ∈ Icc c d) (hz : F z = d) (hr : 0 < r) :
    StrongLimit (fun n => boostAt G.vacuum (G.net.alg (sector (raised z (step n) F) d⁻¹)) r)
      atTop (boostAt G.vacuum (G.net.alg (cone (reverse z F))) r) := by
  have hd := hc.trans_le ((hb z).1.trans (hb z).2)
  refine strong_exhaust G (reverse_standard G hc hf hb z)
    (fun n => standard_sector G (step_pos n) hd (fit hc z _ hf hb))
    (fun _ => isOpen_sector _ _) ?_ (raised_union hc hf hb hz) hr
  intro n m h
  apply sector_anti (raised_anti z F _)
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < n+1)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)

/-- Four-corner identity at every strictly positive minimum, with a
fixed leading coefficient. -/
def PositiveCorners (G : Ground H) (d : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ {A B C D}, Corners ε d 0 A B C D →
    ∀ {r : ℝ}, 0 < r → Identity G d⁻¹ A B C D r

theorem reverse_four (h : Outward c d z A B) (hc : 0 < c)
    (hd : PositiveCorners G d) (hr : 0 < r) :
    boostAt G.vacuum (G.net.alg (cone (reverse z (A ⊓ B)))) r *
      (boostAt G.vacuum (G.net.alg (cone (reverse z A))) r)⁻¹ =
    boostAt G.vacuum (G.net.alg (cone (reverse z B))) r *
      (boostAt G.vacuum (G.net.alg (cone (reverse z (fun _ => d)))) r)⁻¹ := by
  obtain ⟨η,hη,h₁,h₂⟩ := h.gap
  have ha := h₁ z (sub_le_self _ hη.le)
  have hb := h₂ z (le_add_of_nonneg_right hη.le)
  have hab : (A ⊓ B) z = d := by rw [Pi.inf_apply, ha,hb,inf_idem]
  exact (raised_limit G hc (h.left.min h.right) h.both_bound hab hr).four
    (raised_limit G hc h.left h.left_bound ha hr)
    (raised_limit G hc h.right h.right_bound hb hr)
    (raised_limit G hc (F := fun _ => d) (z := z) continuous_const
      (fun _ => ⟨h.span,le_rfl⟩) rfl hr)
    (Eventually.of_forall fun n => hd (step_pos n) (h.corners hc _) hr)

end UniqueCFT.Modular.Sector
end
