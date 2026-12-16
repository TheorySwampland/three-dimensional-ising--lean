module

public import UniqueCFT.Conformal.Notch.Reserve
public import UniqueCFT.Conformal.Notch.Transport
public import UniqueCFT.Entropy.Notch.Level
public import UniqueCFT.Conformal.Modular.Inclusion.Cut
import Mathlib.Tactic.Positivity

/-! From one bounded straight fee per support size to all shallow
spacelike cuts. Both plane algebras and the boosts are physical. No
dilation symmetry or exceptional-radius selection enters this step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {f : Profile} {O E : Set ℂ} {e : ℝ}

open UniqueCFT.Modular.Inclusion
variable {G : Ground H} (K : Kinematics G) {T : Translation H}

include K in
theorem half_dual :
    (Pulse.planeNet G.net (above 0)).commutant = Pulse.planeNet G.net (below 0) := by
  have ha : develop (above 0) = region 0 := (develop_above_plane 0).trans (region_const 0).symm
  have hb : develop (below 0) = reflect ⁻¹' region 0 := by
    rw [develop_below_plane,show (0 : Profile) = const 0 from rfl,region_const]
    ext p
    simp only [mem_ofPred_eq,mem_preimage,reflect,neg_pos]
  rw [Pulse.planeNet_open _ (open_above _),Pulse.planeNet_open _ (open_below _),ha,hb]
  exact K.reflection.base.symm.trans (K.reflection.geometric _ (isOpen_region _))

variable [TopologicalSpace.SeparableSpace H]

include K in
theorem planeCut (ht : T.Covariant G.net.alg) (hu : ‖G.vacuum‖ = 1)
    (hl : Sweep.PlanarLocal (Pulse.planeNet G.net))
    (hs : Removable (Pulse.planeNet G.net)) (ho : Outer (Pulse.planeNet G.net))
    (hp : Compatible (Pulse.planeNet G.net) G.net)
    (hf : Roof f) (c : Choice G.vacuum (Pulse.planeNet G.net) f O) :
    Nonempty (PlaneCut G.net.alg 1 f) := by
  let M := Pulse.planeNet G.net
  by_cases hn : (opening f).Nonempty
  · refine ⟨hp.cut ht hf (fun _ he =>
      c.recover hf hl hs ho hu (plane_cyclic G) hn (opening_test G hl hf hn) he) ?_⟩
    rw [PulseWord.Algebra.cap,VonNeumannAlgebra.commutant_commutant,half_dual K]
    exact join_le.mpr ⟨hl.isotone (lower_half hf),hl.isotone inter_subset_right⟩
  · have hz : ∀ x, f x = 0 := by
      intro x
      refine le_antisymm (le_of_not_gt fun h => hn ?_) (hf.nonneg _)
      exact ⟨⟨x,f x/2⟩,half_pos h,half_lt_self h⟩
    refine ⟨hp.cut ht hf (A := M (above 0)) (fun e he => hl.isotone ?_) ?_⟩
    · intro z h
      change f z.re - e < z.im
      rw [hz]
      exact (sub_lt_self _ he).trans h
    · unfold M
      rw [half_dual K]
      exact hl.isotone (lower_half hf)

include K in
theorem generic (ht : T.Covariant G.net.alg) (hu : ‖G.vacuum‖ = 1)
    (hl : Sweep.PlanarLocal (Pulse.planeNet G.net))
    (hs : Removable (Pulse.planeNet G.net)) (ho : Outer (Pulse.planeNet G.net))
    (hp : Compatible (Pulse.planeNet G.net) G.net)
    (hw : Windows G.vacuum (Pulse.planeNet G.net)) :
    ∀ f, Roof f → GenericPlane G.net f := by
  intro f hf d hd
  obtain ⟨r,z,O,hr,hrd,c⟩ := hw.choose hl.isotone hf hd
  obtain ⟨p⟩ := planeCut K ht hu hl hs ho hp (hf.shrink hr z) c
  let p₀ := p.recenter _ (K.weyl_image (-z) 0)
  let p₁ := p₀.incline hr _ (K.boost_image r hr)
  have he : dilation 1 f = f := by funext x; simp [dilation]
  exact ⟨1/r^2,1,⟨by positivity,hrd⟩,⟨one_pos,one_le_two⟩,
    by rw [sub_self,abs_zero]; exact hd.le, by rw [he]; exact ⟨p₁⟩⟩

end UniqueCFT.Entropy.Notch
end
