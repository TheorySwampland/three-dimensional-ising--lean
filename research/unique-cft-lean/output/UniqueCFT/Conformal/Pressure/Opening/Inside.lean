module

public import UniqueCFT.Conformal.Pressure.Budget.Charge
public import UniqueCFT.Entropy.Pulse.NotchSeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Split off a rectangle by removing its two vertical sides on a
bounded patch and its upper edge on the horizontal plane. This
also treats the original opening inside the entire upper half-plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra Set UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w x y : ℝ}

private theorem split_rectangle (hh : HorizontalRemoval G.net)
    (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (w : ℝ) (hx : 0 < x) (hy : 0 < y) :
    planeNet G.net (opening w) ≤
      join (planeNet G.net (opening w \ closure (rectangle (-x) x y)))
        (planeNet G.net (rectangle (-x) x y)) := by
  let A := opening w ∩ {z : ℂ | z.re ≠ -x}
  have ha : IsOpen A := (opening_open w).inter
    (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hb : Bornology.IsBounded (opening w) := bounded_rectangle _ _ _
  refine (hh.vertical hr (opening_open w) hb (-x)).trans
    ((hh.vertical hr ha (hb.subset inter_subset_left) x).trans ?_)
  apply hh.join (t := y) (ha.inter (isOpen_ne_fun Complex.continuous_re continuous_const))
    ((opening_open w).sdiff isClosed_closure) (open_rectangle _ _ _)
  intro z hz hn
  by_cases he : z ∈ closure (rectangle (-x) x y)
  · rw [closure_rectangle (neg_lt_self hx) hy] at he
    exact Or.inr ⟨⟨lt_of_le_of_ne he.1.1 (Ne.symm hz.1.2),
      lt_of_le_of_ne he.1.2 hz.2⟩,hz.1.1.2.1,lt_of_le_of_ne he.2.2 hn⟩
  exact Or.inl ⟨hz.1.1,he⟩

theorem probe_join (G : Ground H) (hh : HorizontalRemoval G.net)
    (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net)) (hw : 0 < w) :
    let K := planeNet G.net (opening w)
    let E := planeNet G.net (probe (8*w))
    join (cap K.commutant E) E = K ∧ Cyclic (cap K.commutant E) G.vacuum := by
  let K := planeNet G.net (opening w)
  let E := planeNet G.net (probe (8*w))
  let A := opening w \ closure (probe (8*w))
  have ho : IsOpen A := (opening_open w).sdiff isClosed_closure
  have hn : A.Nonempty := by
    refine ⟨⟨0,w/2⟩,⟨⟨neg_lt_zero.mpr hw,hw⟩,half_pos hw,half_lt_self hw⟩,?_⟩
    rw [probe,closure_rectangle (neg_lt_self (by positivity)) (by positivity)]
    intro hz
    exact (show 8*w/256 < w/2 by linarith only [hw]).not_ge hz.2.2
  have hs : E ≤ K := by
    apply planeNet_monotone
    rintro z ⟨⟨ha,hb⟩,hp,hq⟩
    exact ⟨⟨by linarith only [ha,hw],by linarith only [hb,hw]⟩,hp,by linarith only [hq,hw]⟩
  have hi : planeNet G.net A ≤ cap K.commutant E := by
    have ha : Apart K.commutant (planeNet G.net A) :=
      anti (planeNet_monotone _ sdiff_subset)
    have he : Apart (planeNet G.net A) E := planeNet_local _ G.locality
      (disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'))
    exact ha.symm.join_right he
  refine ⟨le_antisymm (join_le.mpr ⟨?_,hs⟩) ?_,(Notch.plane_cyclic G A ho hn).mono hi⟩
  · exact (anti (le_join_left K.commutant E)).trans_eq (VonNeumannAlgebra.commutant_commutant K)
  · exact (split_rectangle hh hr w (by positivity : 0 < 8*w/16) (by positivity : 0 < 8*w/256)).trans
      (join_mono hi le_rfl)

theorem window_join (K : Kinematics G) (hh : HorizontalRemoval G.net)
    (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net)) (hw : 0 < w) :
    join (planeNet G.net (opening w)) (G.net.alg (rest w)) = (oppositeCut G.net 0).commutant := by
  rw [base_below,← Notch.half_dual K,VonNeumannAlgebra.commutant_commutant,rest_eq]
  refine le_antisymm (join_le.mpr ⟨planeNet_monotone _ (fun _ h => h.2.1),
    planeNet_monotone _ (rest_inside _)⟩) ?_
  have h : planeNet G.net (above 0) ≤
      join (planeNet G.net (opening (2*w))) (planeNet G.net (remainder w)) := by
    apply hh.join (t := 0) (open_above _) (opening_open _) (remainder_open _)
    intro z hz _
    by_cases he : z ∈ closure (opening w)
    · rw [opening_closure hw] at he
      obtain ⟨ha,hb⟩ := abs_le.mp he.1
      exact Or.inl ⟨⟨by linarith only [ha,hw],by linarith only [hb,hw]⟩,
        hz,by linarith only [he.2.2,hw]⟩
    exact Or.inr ⟨hz,he⟩
  refine h.trans (join_le.mpr ⟨(split_rectangle hh hr (2*w) hw hw).trans ?_,le_join_right _ _⟩)
  refine join_le.mpr ⟨(planeNet_monotone _ ?_).trans (le_join_right _ _),le_join_left _ _⟩
  exact fun _ hz => ⟨hz.1.2.1,hz.2⟩

end UniqueCFT.Entropy.Pressure.Budget
end
