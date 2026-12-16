module

public import UniqueCFT.Conformal.Pressure.Turn
public import UniqueCFT.Entropy.Pulse.Approximation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# One-sided approximation in a fixed placement

Compare two profiles through their pointwise minimum in the increasing
orientation. The two nonnegative errors integrate to exactly their
absolute difference. The same proof applies after the translation
and modular reflection on the lower side.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {G : Ground H} {K : Kinematics G} {X : VonNeumannAlgebra H}
    {b f g : Profile} {I : Set ℝ} {C ε R a L : ℝ}

theorem PatchDensity.lower (d : PatchDensity G X b I C) (h : Direction (b-g)) :
    PatchDensity G X g I C := by
  refine ⟨d.nonneg,?_⟩
  intro w f hf hc hi he
  apply d.bound hf hc hi
  rw [show b-(w+f) = b-g+(g-(w+f)) by abel]
  exact h.add he

theorem PatchDensity.stability (d : PatchDensity G X b I C) (hc : IsCompact I)
    (hf : Continuous f) (hg : Continuous g) (hf' : Direction (b-f)) (hg' : Direction (b-g))
    (hi : ∀ x, f x ≠ g x → x ∈ I) :
    let w := fun x => min (f x) (g x)
    chargeAt G.vacuum (oppositeCut G.net w) (oppositeCut G.net f) X +
      chargeAt G.vacuum (oppositeCut G.net w) (oppositeCut G.net g) X ≤
        ENNReal.ofReal (C * ∫ x, |f x - g x|) := by
  let w := fun x => min (f x) (g x)
  have hw : Continuous w := hf.min hg
  have hl : w ≤ f := fun _ => min_le_left _ _
  have hr : w ≤ g := fun _ => min_le_right _ _
  have he : ∀ x, w x ≠ f x → x ∈ I := fun x h =>
    hi x fun he => h (min_eq_left he.le)
  have he' : ∀ x, w x ≠ g x → x ∈ I := fun x h =>
    hi x fun he => h (min_eq_right he.ge)
  have ha : HasCompactSupport (f-w) := HasCompactSupport.of_support_subset_isCompact hc
    (fun {x} hx => he x fun he => hx (sub_eq_zero.mpr he.symm))
  have hb : HasCompactSupport (g-w) := HasCompactSupport.of_support_subset_isCompact hc
    (fun {x} hx => he' x fun he => hx (sub_eq_zero.mpr he.symm))
  have ha' : Integrable (fun x => f x - w x) := (hf.sub hw).integrable_of_hasCompactSupport ha
  have hb' : Integrable (fun x => g x - w x) := (hg.sub hw).integrable_of_hasCompactSupport hb
  refine (add_le_add ((d.lower hf').between hc hw hf hl he)
    ((d.lower hg').between hc hw hg hr he')).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg d.nonneg (integral_nonneg fun x => sub_nonneg.mpr (hl x)))
    (mul_nonneg d.nonneg (integral_nonneg fun x => sub_nonneg.mpr (hr x))),
    ← mul_add, ← integral_add ha' hb']
  have hsum (x : ℝ) : f x - w x + (g x - w x) = |f x-g x| := by
    unfold w
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, sub_self, zero_add, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h, sub_self, add_zero, abs_of_nonneg (sub_nonneg.mpr h)]
  simp only [hsum]

/-- Both orientations use exactly the same increment after identifying
the appropriate null plane. -/
structure FeeFrame (Ω : H) where
  map : VonNeumannAlgebra H → VonNeumannAlgebra H
  preserve : ∀ P Q X, chargeAt Ω (map P) (map Q) (map X) = chargeAt Ω P Q X

def FeeFrame.identity (Ω : H) : FeeFrame Ω := ⟨id,fun _ _ _ => rfl⟩

def FeeFrame.lower (K : Kinematics G) (V : Pulse.RailMotion G.net G.vacuum R)
    (hΩ : ‖G.vacuum‖ = 1) (a : ℝ) : FeeFrame G.vacuum where
  map X := (mirror G.base).image (conjugate (turn K V a) X)
  preserve P Q X := by
    have hJ : (mirror G.base).act G.vacuum = G.vacuum :=
      UniqueCFT.Modular.modularConjugation_vacuum G.base.1 G.base.2
    have he := (mirror G.base).charge_eq hΩ (conjugate (turn K V a) P)
      (conjugate (turn K V a) Q) (conjugate (turn K V a) X)
    rw [hJ, chargeAt_fixed _ hΩ (turn_fixes K V a)] at he
    exact he

theorem FeeFrame.lower_cut (D : CutData K.system)
    (V : Pulse.RailMotion G.net G.vacuum R) (hΩ : ‖G.vacuum‖ = 1) (i : Rails a L) :
    (FeeFrame.lower K V hΩ a).map (G.net.alg i.lower) = oppositeCut G.net (-i.k) := by
  simp only [FeeFrame.lower]
  rw [turn_on_open D V _ i.open_lower, translate_lower, ← reflected_cut K, neg_neg]

variable {ι : Type*} [Preorder ι] {r : RailFamily G.vacuum ι}
    {p : Placement r} {i j k : ι}

theorem PatchDensity.near (v : Vacuum G.vacuum) (p : Placement r) (side : Bool)
    (m : FeeFrame G.vacuum) (hki : k ≤ i) (hkj : k ≤ j)
    (ei : r.moving (!side) k = r.moving (!side) i)
    (ej : r.moving (!side) k = r.moving (!side) j)
    (d : PatchDensity G (m.map (join (r.fixed side k) (join p.left p.right))) b I C)
    (hi : m.map (r.moving side i) = oppositeCut G.net f)
    (hj : m.map (r.moving side j) = oppositeCut G.net g)
    (hk : m.map (r.moving side k) = oppositeCut G.net (fun x => min (f x) (g x)))
    (hc : IsCompact I) (hf : Continuous f) (hg : Continuous g)
    (hf' : Direction (b-f)) (hg' : Direction (b-g)) (hs : ∀ x, f x ≠ g x → x ∈ I)
    (he : 0 < ε) (ht : C * (∫ x, |f x-g x|) < ε) :
    p.Near i j ε := by
  refine ⟨k,hki,hkj,?_⟩
  rw [p.expense_move v side hki ei, p.expense_move v side hkj ej]
  let T := join (r.fixed side k) (join p.left p.right)
  change chargeAt G.vacuum (r.moving side k) (r.moving side i) T +
    chargeAt G.vacuum (r.moving side k) (r.moving side j) T < _
  rw [← m.preserve _ (r.moving side i), ← m.preserve _ (r.moving side j), hi, hj, hk]
  exact (d.stability hc hf hg hf' hg' hs).trans_lt ((ENNReal.ofReal_lt_ofReal_iff he).mpr ht)

end UniqueCFT.Entropy.Pressure
end
