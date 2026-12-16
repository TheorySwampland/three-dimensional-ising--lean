module

public import UniqueCFT.Conformal.Modular.Bisognano.Cyclic
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Conformal.Diamond.LocalPair
public import UniqueCFT.Conformal.Spectrum.Boost
public import UniqueCFT.Conformal.Spectrum.ReflectionNet
public import UniqueCFT.Conformal.Spectrum.Reverse
import Mathlib.Tactic.Linarith

/-!
# The two real wedge spaces

A real ordered word agrees with its reverse by adjacent Wightman
locality. The weak commutant identity then puts it in the real space
of the right wedge. For its reflection only the inclusion of the
opposite algebra in the commutant is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open UniqueCFT.Geometry QFTInfra.Foundation QFTInfra.WightmanAxiom GNS GNS.Spectrum
open GNS.Spectrum.Wick UniqueCFT.Modular.Inclusion
open scoped InnerProductSpace

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

/-- The physical magnetic local algebra in null coordinates. -/
def magnetic (R : WightmanFamily 2) (O : Set Wedge.Point) :=
  Edge.localAlg R (Diamond.nullFrame ⁻¹' O)

abbrev right (R : WightmanFamily 2) := magnetic R (Wedge.region 0)
abbrev left (R : WightmanFamily 2) := magnetic R (Wedge.opposite 0)

theorem wedge_mem {x : Point 2} : Diamond.nullFrame x ∈ Wedge.region 0 ↔ rightWedge x := by
  change Diamond.nullFrame x ∈ Wedge.region (Wedge.const 0) ↔ _
  rw [Wedge.region_const]
  change 0 < x 1 - x 0 ∧ 0 < x 1 + x 0 ↔ |x 0| < x 1
  rw [abs_lt]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem magnetic_cyclic (h : Pair E R) {O : Set Wedge.Point}
    (ho : IsOpen O) (hn : O.Nonempty) : Cyclic (magnetic R O) (GNS.vacuum R) := by
  obtain ⟨x,hx⟩ := hn
  apply cyclic_localAlg h (ho.preimage Diamond.nullFrame.continuous)
  exact ⟨Diamond.nullFrame.symm x,by simpa using hx⟩

theorem right_standard (h : Pair E R) (hl : left R ≤ (right R).commutant) :
    StandardAt (right R) (GNS.vacuum R) := by
  refine ⟨magnetic_cyclic h (Wedge.isOpen_region _) Wedge.Allowed.zero.nonempty, ?_⟩
  have hn : (Wedge.opposite 0).Nonempty := by
    obtain ⟨p,hp⟩ := Wedge.Allowed.zero.nonempty
    refine ⟨Wedge.reflect p, ?_⟩
    change Wedge.reflect (Wedge.reflect p) ∈ Wedge.region (-0)
    simpa [Wedge.reflect] using hp
  intro v
  refine closure_mono ?_ (magnetic_cyclic h (Wedge.isOpen_opposite 0) hn v)
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨_, hl A.property⟩,rfl⟩

theorem ordered_mem (hs : StandardAt (right R) (GNS.vacuum R)) (u : WedgeWord n) :
    u.vector R ∈ localSpace (right R) (GNS.vacuum R) := by
  have hu : ∀ f ∈ List.ofFn u.f, Edge.Supported (Diamond.nullFrame ⁻¹' Wedge.region 0) f := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨u.compact i,fun x hx => wedge_mem.mpr (u.first i x hx)⟩
  have hg : Graph (standard hs.1 hs.2) (u.vector R) (u.vector R) := by
    apply Diamond.graph_of_local_pair
    intro B hB hb
    have he := Edge.move_word R hB hu []
    rw [List.append_nil, vector_reverse R u, ← ContinuousLinearMap.adjoint_inner_right B (u.vector R) (GNS.vacuum R),
      ← ContinuousLinearMap.star_eq_adjoint, hb.star_eq] at he
    exact he
  have hm := (standard hs.1 hs.2).toClosedSubmodule.smul_mem (1/2 : ℝ) hg.1
  rwa [show (1/2 : ℝ) • (u.vector R + u.vector R) = u.vector R by module] at hm

theorem boost_right (R : WightmanFamily 2) (t : ℝ) :
    Wedge.conjugate (boostUnitary R 0 t) (right R) = right R := by
  rw [right, magnetic, Edge.localAlg_boost, Wedge.boost_region (Real.exp_pos t), smul_zero]

theorem boost_mem (t : ℝ) {x : GNS.space R}
    (hx : x ∈ localSpace (right R) (GNS.vacuum R)) :
    (Diamond.boostGroup R 0).U t x ∈ localSpace (right R) (GNS.vacuum R) := by
  have he := (localSpace_covariant (boostUnitary R 0 t) _ _ _).mp hx
  rwa [boost_right, boostUnitary_vacuum] at he

theorem mirror_right (R : WightmanFamily 2) :
    (wedgeConjugation R).image (right R) = left R := by
  rw [right, left, magnetic, magnetic, Edge.localAlg_mirror, Wedge.opposite, neg_zero]

theorem reflected_mem (hl : left R ≤ (right R).commutant) {x : GNS.space R}
    (hx : x ∈ localSpace (right R) (GNS.vacuum R)) :
    reflectionMap R x ∈ (localSpace (right R) (GNS.vacuum R)).symplComp := by
  apply commutant_le
  refine closure_minimal ?_
    ((localSpace (right R).commutant (GNS.vacuum R)).isClosed.preimage
      (reflectionMap R).continuous) hx
  rintro _ ⟨A,hA,ha,rfl⟩
  have hm := (wedgeConjugation R).push_mem_image hA
  rw [mirror_right] at hm
  have hn : IsSelfAdjoint ((wedgeConjugation R).push A) := by
    rw [IsSelfAdjoint, ← (wedgeConjugation R).push_star, ha.star_eq]
  have he := selfAdjoint_mem (hl hm) hn (GNS.vacuum R)
  change reflectionMap R (A (reflectionMap R (GNS.vacuum R))) ∈ _ at he
  rwa [reflectionMap_vacuum] at he

end UniqueCFT.Modular.Bisognano
end
