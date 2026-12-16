module

public import UniqueCFT.Conformal.Pressure.Budget.Reserve
public import UniqueCFT.Entropy.Pulse.Short.Rejoin

/-! Local comparison of a signed remote background with the flat cut.
The same relative commutant is used both for the physical rejoining
equalities and for the two vanishing openings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Pulse PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w : ℝ} {g f : Profile}

theorem join_rest (K : Kinematics G) (D : CutData K.system)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net) (hf : Small w f) :
    join (cap (oppositeCut G.net f) (G.net.alg (rest w))) (G.net.alg (rest w)) =
      G.net.cut f := by
  have he := Aperture.rejoin D hh hr hp (Remote.zero hf.pos) hf
  rw [zero_add] at he
  exact he

set_option maxHeartbeats 500000 in
theorem upper_rectangle_of_range [TopologicalSpace.SeparableSpace H]
    (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (ht : ThinRange G.vacuum (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net)
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ p ∈ V, ∀ q ∈ σ.graph, ¬spacelike p q → q ∈ V) → Nonempty (CompactTests G.net V))
    (hg : Remote w g) (hf : Small w f) :
    Nonempty (UpperRectangle G.vacuum
      (oppositeCut G.net g) (oppositeCut G.net (g+f))
      (G.net.alg (region g ∩ Geometry.Pulse.Short.outside w))
      (oppositeCut G.net 0) (oppositeCut G.net f) (G.net.alg (rest w))) := by
  have hz := Small.zero hf.pos
  obtain ⟨left,right,mirror,ha,hn⟩ := added_of_range K D v hl ht hh hp hg hf
    (join_rest K D hh hr hp hz) (join_rest K D hh hr hp hf)
  refine ⟨G.net.alg (leftover w g),left,right,mirror,le_rfl,remote_test hct hg,
    Aperture.disjoint hh hz g,?_,?_,ha,hn⟩
  · rw [commutant_opposite D hg.continuous hg.toRegular.subquadratic]
    have he := Aperture.rejoin D hh hr hp hg hz
    rw [add_zero] at he
    exact he
  · rw [commutant_opposite D (hg.continuous.add hf.continuous) (hf.sum_subquadratic hg)]
    have he := Aperture.rejoin D hh hr hp hg hf
    exact he

theorem upper_rectangle [TopologicalSpace.SeparableSpace H]
    (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (ht : ThinControl G.vacuum (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net)
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ p ∈ V, ∀ q ∈ σ.graph, ¬spacelike p q → q ∈ V) → Nonempty (CompactTests G.net V))
    (hg : Remote w g) (hf : Small w f) :
    Nonempty (UpperRectangle G.vacuum
      (oppositeCut G.net g) (oppositeCut G.net (g+f))
      (G.net.alg (region g ∩ Geometry.Pulse.Short.outside w))
      (oppositeCut G.net 0) (oppositeCut G.net f) (G.net.alg (rest w))) :=
  upper_rectangle_of_range K D v hl ht.range hh hr hp hct hg hf

end UniqueCFT.Entropy.Pressure.Budget
end
