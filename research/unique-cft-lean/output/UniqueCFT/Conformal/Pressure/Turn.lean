module

public import UniqueCFT.Conformal.Pressure.Rail
public import UniqueCFT.Conformal.Pressure.Regular
public import UniqueCFT.Entropy.Pulse.FrameMotion

/-!
# Physical motions for the comparison on the lower rail

The abstract spacetime translation in the cut construction need not
fix the vacuum. The same displacement acts on the relevant algebras
by reflecting the spatial coordinate, translating in the other null
direction and reflecting back. Each of these operations fixes the
vacuum. This also removes the separate mixed-comparison hypothesis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {R a L : ℝ}
    {D : CutData K.system} {i j : Rails.GuardedPair a L}

theorem MixedCut.of_cutData (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1) : MixedCut G :=
  fun hw hf hh hp => profile_charge_mixed D hΩ hw hf hh hp

def turn (K : Kinematics G) (V : Pulse.RailMotion G.net G.vacuum R) (a : ℝ) :
    Motion H := V.op * (K.weyl.vertical a * V.op)

theorem turn_fixes (K : Kinematics G) (V : Pulse.RailMotion G.net G.vacuum R) (a : ℝ) :
    turn K V a G.vacuum = G.vacuum := by
  simp only [turn, LinearIsometryEquiv.coe_mul, Function.comp_apply, V.fixes, K.vacuum_vertical]

theorem turn_on_open (D : CutData K.system) (V : Pulse.RailMotion G.net G.vacuum R)
    (a : ℝ) {U : Set Point} (ho : IsOpen U) :
    conjugate (turn K V a) (G.net.alg U) = conjugate (railShift D a) (G.net.alg U) := by
  have hi : IsOpen (nullMove 0 0 a '' (railFrame R '' U)) := by
    have he : nullMove 0 0 a '' (railFrame R '' U) =
        nullMove 0 0 (-a) ⁻¹' (railFrame R '' U) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        simpa [nullMove] using hq
      · intro hp
        exact ⟨_,hp,by simp [nullMove]⟩
    rw [he]
    exact (isOpen_railFrame _ ho).preimage (by unfold nullMove; fun_prop)
  rw [turn, conjugate_mul, conjugate_mul, V.image _ ho, K.vertical_image _ _
    (isOpen_railFrame _ ho), V.image _ hi, railShift,
    UniqueCFT.Modular.Table.translate_eq (N := G.net) D.covariant, image_image, image_image]
  have he : (fun x => railFrame R (nullMove 0 0 a (railFrame R x))) =
      (fun p : Point => p + (-a,0,0)) := by
    funext p
    change _ = (p.1 + -a,p.2.1+0,p.2.2+0)
    simp only [railFrame, nullMove, zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, Prod.mk.injEq, true_and]
    constructor <;> ring
  rw [he]

namespace RailRoom

variable (d : RailRoom D a L) (hΩ : ‖G.vacuum‖ = 1) (V : Pulse.RailMotion G.net G.vacuum R)

include d hΩ V in
theorem lower_turn (e : i ≤ j) :
    chargeAt G.vacuum (G.net.alg i.val.lower) (G.net.alg j.val.lower)
      (join (G.net.alg j.val.upper) (G.net.alg (tails a L))) ≠ ⊤ := by
  have h := (guarded_changes e).2.1.finite K hΩ (MixedCut.of_cutData D hΩ) (d.lower e)
  rw [← reflected_charge K hΩ, neg_neg, neg_neg, lowerTest, Conjugation.image_twice] at h
  rw [← chargeAt_fixed _ hΩ (turn_fixes K V a), turn_on_open D V _ i.val.open_lower,
    turn_on_open D V _ j.val.open_lower, translate_lower, translate_lower, conjugate_join,
    turn_on_open D V _ j.val.open_upper, turn_on_open D V _ (open_tails _ _), ← conjugate_join]
  exact h

include d hΩ V in
theorem once_turn (e : i ≤ j) :
    ∃ n, chargeAt G.vacuum (G.net.alg j.val.lower).commutant
      (G.net.alg i.val.lower).commutant (G.net.alg (Geometry.Pulse.remote a n)) ≠ ⊤ := by
  obtain ⟨n,hn⟩ := d.remote e
  have hd (l : Rails a L) : (G.net.cut l.k).commutant = oppositeCut G.net l.k :=
    D.dual l.k_cont l.subquadratic_k
  refine ⟨n,?_⟩
  rw [← chargeAt_fixed _ hΩ (turn_fixes K V a), ← conjugate_commutant, ← conjugate_commutant,
    turn_on_open D V _ j.val.open_lower, turn_on_open D V _ i.val.open_lower,
    turn_on_open D V _ (open_remote a n), translate_lower, translate_lower, hd, hd]
  exact (guarded_changes e).2.2.finite K hΩ (MixedCut.of_cutData D hΩ) hn

end RailRoom
end UniqueCFT.Entropy.Pressure
end
