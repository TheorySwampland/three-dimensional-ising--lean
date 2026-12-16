module

public import UniqueCFT.Entropy.Pressure.Family
public import UniqueCFT.Entropy.Pressure.Haar
public import UniqueCFT.Entropy.Contact.Motion
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal invariance of the pressure on the opposite wedge

The spatial translation is one of the physical Weyl motions. Both
endpoints of each charge transform by the same motion. This also gives
the covariance of a single detector, needed when packing translates
into a common finite rectangle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra Set Filter Topology
open scoped ENNReal

def translate (t : ℝ) (f : Profile) : Profile := fun x => f (t+x)

def gap (a b : ℝ) : Set Point := {p | p.1 < -a ∧ p.2.2 < -b}

theorem isOpen_gap (a b : ℝ) : IsOpen (gap a b) :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)

theorem Direction.translate {f : Profile} (hf : Direction f) (t : ℝ) :
    Direction (Pressure.translate t f) := by
  obtain ⟨A,hA⟩ := hf.bounded
  exact ⟨fun x => hf.nonneg (t+x), hf.continuous.comp (continuous_const.add continuous_id),
    ⟨A,fun x => hA (t+x)⟩⟩

private def horizontal (t : ℝ) : Point ≃ₜ Point where
  toFun := weylMove t 0
  invFun := weylMove (-t) 0
  left_inv p := by simp [weylMove, nullMove]
  right_inv p := by simp [weylMove, nullMove]
  continuous_toFun := by unfold weylMove nullMove; fun_prop
  continuous_invFun := by unfold weylMove nullMove; fun_prop

theorem translate_region (t : ℝ) (f : Profile) :
    weylMove (-t) 0 '' region f = region (translate t f) := by
  let d := horizontal t
  have he : weylMove (-t) 0 '' region f = d ⁻¹' region f := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change d (d.symm q) ∈ region f
      rwa [d.apply_symm_apply]
    · exact fun h => ⟨d p,h,d.symm_apply_apply p⟩
  rw [he, region, region, d.preimage_interior]
  congr 1
  ext p
  change (0 < (weylMove t 0 p).1 ∧ f ≤ cover (weylMove t 0 p)) ↔
    (0 < p.1 ∧ translate t f ≤ cover p)
  simp only [weylMove, nullMove, zero_mul, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h x
    have h' := h (t+x)
    simp only [cover] at h'
    rw [show p.2.1+t-(t+x) = p.2.1-x by ring] at h'
    exact h'
  · intro h x
    have h' := h (x-t)
    rw [cover, translate, add_sub_cancel, show p.2.1-(x-t) = p.2.1+t-x by ring] at h'
    exact h'

theorem translate_gap (t a b : ℝ) : weylMove (-t) 0 '' gap a b = gap a b := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa [gap, weylMove, nullMove] using hq
  · intro hp
    refine ⟨weylMove t 0 p, ?_, (horizontal t).symm_apply_apply p⟩
    simpa [gap, weylMove, nullMove] using hp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {F : VonNeumannAlgebra H} {a b : ℝ} {f : Profile}

theorem gap_apart {N : Net H} (hl : Local N.alg) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Apart (N.cut 0) (N.alg (gap a b)) := by
  apply hl _ _ (isOpen_gap _ _) (isOpen_region _)
  intro p hp q hq
  change q ∈ region (Geometry.Wedge.const 0) at hq
  rw [region_const] at hq
  exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg
    (sub_neg.mpr (hp.1.trans_le ((neg_nonpos.mpr ha).trans hq.1.le)))
    (sub_neg.mpr (hp.2.trans_le ((neg_nonpos.mpr hb).trans hq.2.le)))) (sq_nonneg _)

theorem horizontal_cut (S : System H) (t : ℝ) (f : Profile) :
    conjugate (S.weyl.op (-t) 0) (S.net.cut f) = S.net.cut (translate t f) := by
  rw [Net.cut, S.weyl_image _ _ _ (isOpen_region _), translate_region]
  rfl

theorem horizontal_detector (hΩ : ‖S.modular.vacuum‖ = 1) (t : ℝ)
    (F : VonNeumannAlgebra H) (f : Profile) :
    first (observe S.modular.vacuum S.net.cut (conjugate (S.weyl.op (-t) 0) F))
        0 (translate t f) = first (observe S.modular.vacuum S.net.cut F) 0 f := by
  have he (g : Profile) := mutualInfo_conjugate (S.weyl.op (-t) 0) hΩ F (S.net.cut g)
  simp only [S.vacuum_weyl, horizontal_cut] at he
  simp only [first, secantRate, observe, zero_add]
  apply iSup_congr
  intro s
  apply iSup_congr
  intro _
  rw [← he 0, ← he (s • f)]
  rfl

theorem horizontal_total (hΩ : ‖S.modular.vacuum‖ = 1) (t a b : ℝ) (f : Profile) :
    total S.modular.vacuum S.net.cut (S.net.alg (gap a b)) 0 (translate t f) =
      total S.modular.vacuum S.net.cut (S.net.alg (gap a b)) 0 f := by
  have hl (s : ℝ) (g : Profile) :
      total S.modular.vacuum S.net.cut (S.net.alg (gap a b)) 0 g ≤
        total S.modular.vacuum S.net.cut (S.net.alg (gap a b)) 0 (translate s g) := by
    apply total_le
    intro F hF hX
    rw [← horizontal_detector hΩ s]
    have h := conjugate_mono (S.weyl.op (-s) 0) hX
    rw [S.weyl_image _ _ _ (isOpen_gap _ _), translate_gap] at h
    exact first_le_total (hF.conjugate _) h
  have hr := hl (-t) (translate t f)
  rw [show translate (-t) (translate t f) = f by funext x; simp [translate]] at hr
  exact le_antisymm hr (hl _ _)

end UniqueCFT.Entropy.Pressure
end
