module

public import UniqueCFT.Conformal.Pressure.Compact
public import UniqueCFT.Conformal.Modular.Table.Translation
public import UniqueCFT.Entropy.Pulse.RailGuard
public import UniqueCFT.Geometry.Wedge.Profile
import Mathlib.Tactic.Linarith

/-!
# Local controls for a pair of guarded rails

The upper rail uses the opposite cut directly. For the lower rail,
translate the null plane back to the origin and apply modular
reflection. For the commutant of the lower rail, cut duality alone
suffices after the translation. This supplies three of the finite
estimates in the remote exhaustion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {X : VonNeumannAlgebra H} {a L : ℝ}
    {i j : Rails.GuardedPair a L}

theorem guarded_changes (e : i ≤ j) :
    CompactChange i.val.g j.val.g (Ioo 0 L) ∧
    CompactChange (-i.val.k) (-j.val.k) (Ioo 0 L) ∧
    CompactChange j.val.k i.val.k (Ioo 0 L) := by
  obtain ⟨ε,hε,h⟩ := i.property.shared j.property
  have hs : Icc ε (L-ε) ⊆ Ioo 0 L :=
    fun _ hx => ⟨hε.trans_le hx.1, hx.2.trans_lt (sub_lt_self _ hε)⟩
  have he (x : ℝ) (hx : x ∉ Icc ε (L-ε)) :
      i.val.g x = j.val.g x ∧ i.val.k x = j.val.k x := by
    have hc : x ≤ ε ∨ L-ε ≤ x := by
      contrapose! hx
      exact ⟨hx.1.le,hx.2.le⟩
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h x hc
    exact ⟨h₁.trans h₃.symm,h₂.trans h₄.symm⟩
  have hle : i.val ≤ j.val := e
  refine ⟨⟨i.val.g_cont,j.val.g_cont,hle.1,_,isCompact_Icc,hs,?_⟩,
    ⟨i.val.k_cont.neg,j.val.k_cont.neg,neg_le_neg hle.2,_,isCompact_Icc,hs,?_⟩,
    ⟨j.val.k_cont,i.val.k_cont,hle.2,_,isCompact_Icc,hs,?_⟩⟩
  · exact fun x hx => by_contra fun hn => hx (he x hn).1
  · exact fun x hx => by_contra fun hn => hx (congrArg Neg.neg (he x hn).2)
  · exact fun x hx => by_contra fun hn => hx (he x hn).2.symm

def railShift (D : CutData K.system) (a : ℝ) : Motion H :=
  UniqueCFT.Modular.Table.translation D.translation (-a,0,0)

def lowerTest (D : CutData K.system) (a : ℝ) (X : VonNeumannAlgebra H) :=
  (mirror G.base).image (conjugate (railShift D a) X)

theorem translate_lower (D : CutData K.system) (i : Rails a L) :
    conjugate (railShift D a) (G.net.alg i.lower) = G.net.cut i.k := by
  have he : (fun p : Point => p + (-a,0,0)) = shiftRail a := by
    funext p
    change (p.1 + -a, p.2.1+0, p.2.2+0) = shiftRail a p
    simp [shiftRail, sub_eq_add_neg]
  have hs : Function.Surjective (shiftRail a) := by
    intro p
    exact ⟨(p.1+a,p.2.1,p.2.2),by simp [shiftRail]⟩
  rw [railShift, UniqueCFT.Modular.Table.translate_eq (N := G.net) D.covariant, he, Rails.lower,
    hs.image_preimage]
  rfl

theorem charge_lower (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (ht : D.translation.op (-a,0,0) G.vacuum = G.vacuum)
    (i j : Rails a L) (X : VonNeumannAlgebra H) :
    chargeAt G.vacuum (G.net.alg i.lower) (G.net.alg j.lower) X =
      chargeAt G.vacuum (oppositeCut G.net (-i.k)) (oppositeCut G.net (-j.k)) (lowerTest D a X) := by
  have hm : railShift D a G.vacuum = G.vacuum := ht
  rw [← chargeAt_fixed _ hΩ hm, translate_lower, translate_lower,
    ← reflected_charge K hΩ, neg_neg, neg_neg, lowerTest, Conjugation.image_twice]

theorem charge_lower_commutant (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (ht : D.translation.op (-a,0,0) G.vacuum = G.vacuum)
    (i j : Rails a L) (X : VonNeumannAlgebra H) :
    chargeAt G.vacuum (G.net.alg i.lower).commutant (G.net.alg j.lower).commutant X =
      chargeAt G.vacuum (oppositeCut G.net i.k) (oppositeCut G.net j.k)
        (conjugate (railShift D a) X) := by
  have hm : railShift D a G.vacuum = G.vacuum := ht
  have hd (l : Rails a L) : (G.net.cut l.k).commutant = oppositeCut G.net l.k :=
    D.dual l.k_cont l.subquadratic_k
  rw [← chargeAt_fixed _ hΩ hm, ← conjugate_commutant, ← conjugate_commutant,
    translate_lower, translate_lower, hd, hd]

/-- Local rooms can depend on the pair of profiles and on the point.
Only the index of the remote test is shared over a single compact
change of the lower profile. -/
structure RailRoom (D : CutData K.system) (a L : ℝ) : Prop where
  upper : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∀ x ∈ Ioo 0 L,
    LocalRoom G (join (G.net.alg i.val.lower) (G.net.alg (tails a L))) j.val.g x
  lower : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∀ x ∈ Ioo 0 L,
    LocalRoom G (lowerTest D a (join (G.net.alg j.val.upper) (G.net.alg (tails a L)))) (-j.val.k) x
  remote : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∃ n, ∀ x ∈ Ioo 0 L,
    LocalRoom G (conjugate (railShift D a) (G.net.alg (Geometry.Pulse.remote a n))) i.val.k x

namespace RailRoom

variable {D : CutData K.system} (d : RailRoom D a L) (hΩ : ‖G.vacuum‖ = 1)
    (h : MixedCut G) (ht : D.translation.op (-a,0,0) G.vacuum = G.vacuum)

include d hΩ h in
theorem upper_finite (e : i ≤ j) :
    chargeAt G.vacuum (G.net.alg i.val.upper) (G.net.alg j.val.upper)
      (join (G.net.alg i.val.lower) (G.net.alg (tails a L))) ≠ ⊤ :=
  (guarded_changes e).1.finite K hΩ h (d.upper e)

include d hΩ h ht in
theorem lower_finite (e : i ≤ j) :
    chargeAt G.vacuum (G.net.alg i.val.lower) (G.net.alg j.val.lower)
      (join (G.net.alg j.val.upper) (G.net.alg (tails a L))) ≠ ⊤ := by
  rw [charge_lower D hΩ ht]
  exact (guarded_changes e).2.1.finite K hΩ h (d.lower e)

include d hΩ h ht in
theorem once (e : i ≤ j) :
    ∃ n, chargeAt G.vacuum (G.net.alg j.val.lower).commutant
      (G.net.alg i.val.lower).commutant (G.net.alg (Geometry.Pulse.remote a n)) ≠ ⊤ := by
  obtain ⟨n,hn⟩ := d.remote e
  refine ⟨n,?_⟩
  rw [charge_lower_commutant D hΩ ht]
  exact (guarded_changes e).2.2.finite K hΩ h hn

end RailRoom
end UniqueCFT.Entropy.Pressure
end
