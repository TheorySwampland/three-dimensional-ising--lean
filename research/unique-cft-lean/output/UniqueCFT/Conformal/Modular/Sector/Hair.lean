module

public import UniqueCFT.Conformal.Modular.Sector.Fill
public import UniqueCFT.Geometry.Sector.Separation
public import UniqueCFT.Geometry.Sector.Constant
import Mathlib.Tactic.Linarith

/-!
# Thin angular openings and strong modular convergence

The geometric inner approximation uses only finitely many fixed tips.
The identification with the full commutant is kept separate and uses
exactly the quadratic duality inclusion at the target radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector UniqueCFT.Modular.Inclusion Entropy.Pulse Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (K : Kinematics G) (D : CutData K.system)
    {R : ℝ} (V : RailMotion G.net G.vacuum R)
    {c d : ℝ} {F : ℕ → Profile} {Z : Finset ℝ} {ε : ℕ → ℝ}

theorem punctured_lower (G : Ground H) (hc : 0 < c) (hd : c ≤ d)
    (hlo : ∀ n, const c ≤ F n) (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d) :
    LocalLower G.net (punctured d⁻¹ c⁻¹ Z)
      (fun n => (G.net.alg (cone (F n))).commutant) atTop := by
  intro p hp
  obtain ⟨T,ht,hp,hs⟩ := separation hc hd hlo he hF hp
  refine ⟨T,ht,hp,?_⟩
  filter_upwards [hs] with n hn
  refine G.locality _ _ (isOpen_cone _) ht ?_
  intro q hq p hp
  have h := hn p hp q hq
  unfold spacelike at *
  linarith only [h]

include D in
theorem exterior_dual_le (hdq : (G.net.cut (quad d)).commutant ≤ G.net.alg (opposite (quad d)))
    (hd : 0 < d) :
    (G.net.alg (cone (const d))).commutant ≤ G.net.alg (exterior d⁻¹) := by
  rw [cone_const hd,exterior_eq hd]
  let a : Point := (d⁻¹,0,0)
  have hx (S : Set Point) :
      G.net.alg (shifted a S) = conjugate (Table.translation D.translation (-a)) (G.net.alg S) := by
    rw [Table.translate_eq (N := G.net) D.covariant]
    congr 1
    ext x
    refine ⟨fun h => ⟨x+a,h,add_neg_cancel_right _ _⟩,?_⟩
    rintro ⟨p,hp,rfl⟩
    change p + -a + a ∈ S
    rwa [neg_add_cancel_right]
  rw [hx, hx, conjugate_commutant]
  exact conjugate_mono _ hdq

variable [TopologicalSpace.SeparableSpace H]

include D V in
theorem exterior_core (hc : 0 < c) (hd : c ≤ d)
    (hlo : ∀ n, const c ≤ F n) (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d) :
    CoreFor (eventual (fun n => (G.net.alg (cone (F n))).commutant) atTop)
      (G.net.alg (exterior d⁻¹)) := by
  have ha := inv_pos.mpr (hc.trans_le hd)
  rw [← punctured_eq K D V ha (inv_anti₀ hc hd) Z]
  exact (punctured_lower G hc hd hlo he hF).core (isOpen_punctured ha _ _)

include D V in
theorem hair_core (hdq : (G.net.cut (quad d)).commutant ≤ G.net.alg (opposite (quad d)))
    (hc : 0 < c) (hd : c ≤ d)
    (hlo : ∀ n, const c ≤ F n) (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d) :
    CoreFor (eventual (fun n => (G.net.alg (cone (F n))).commutant) atTop)
      (G.net.alg (cone (const d))).commutant := by
  intro T hT
  have h := exterior_core K D V hc hd hlo he hF T hT
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
    VonNeumannAlgebra.mem_commutant_iff.mp h A (exterior_dual_le K D hdq (hc.trans_le hd) hA)

include D V in
theorem hair_strong (hdq : (G.net.cut (quad d)).commutant ≤ G.net.alg (opposite (quad d)))
    (hc : 0 < c) (hd : c ≤ d) (hlo : ∀ n, const c ≤ F n) (hhi : ∀ n, F n ≤ const d)
    (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d)
    (hs : StandardAt (G.net.alg (cone (const d))) G.vacuum)
    (hs' : ∀ n, StandardAt (G.net.alg (cone (F n))) G.vacuum) (r : ℝ) :
    StrongLimit (fun n => boostAt G.vacuum (G.net.alg (cone (F n))) r) atTop
      (boostAt G.vacuum (G.net.alg (cone (const d))) r) := by
  have hi : LocalLower G.net (cone (const d)) (fun n => G.net.alg (cone (F n))) atTop :=
    fun _ hp => ⟨_,isOpen_cone _,hp,Eventually.of_forall fun n => G.net.mono (cone_anti (hhi n))⟩
  simp only [boostAt_eq hs,fun n => boostAt_eq (hs' n)]
  exact algebra_motion_limit hs.1 hs.2 (fun n => (hs' n).1) (fun n => (hs' n).2)
    (eventual_inner (hi.core (isOpen_cone _)) _)
    (eventual_inner (hair_core K D V hdq hc hd hlo he hF) _) _

end UniqueCFT.Modular.Sector
end
