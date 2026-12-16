module

public import UniqueCFT.Conformal.Pressure.Budget.Squeeze
public import UniqueCFT.Conformal.Pressure.Local
import Mathlib.Tactic.Linarith

/-! A weighted change of a continuous subquadratic profile is
implemented by a vacuum-preserving motion tending strongly to the
identity. A single fixed quadratic lift works even when neither
profile admits a constant lower bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Filter Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {G : Ground H} {K : Kinematics G}
    {h : Profile} {g : ℕ → Profile}

def liftedMotion (S : System H) (f : Profile) :=
  (S.flow (quad 1) 1)⁻¹ * S.flow (f + quad 1) 1

omit [CompleteSpace H] in
private theorem inverse_fixes (u : Motion H) {Ω : H} (he : u Ω = Ω) : u⁻¹ Ω = Ω :=
  (congrArg u.symm he).symm.trans (u.symm_apply_apply _)

theorem lifted_fixes (S : System H) (hc : Continuous h) (hs : Subquadratic h) :
    liftedMotion S h S.modular.vacuum = S.modular.vacuum := by
  have hu : S.flow (quad 1) 1 S.modular.vacuum = S.modular.vacuum :=
    (S.path (Allowed.parabolic one_pos 0 0)).fix 1
  rw [liftedMotion,LinearIsometryEquiv.coe_mul,Function.comp_apply,
    (S.path (hs.lift hc one_pos)).fix]
  exact inverse_fixes _ hu

theorem lifted_limit (hr : Realized S.modular (S.net.cut 0)) (hd : S.Strong)
    (hc : Continuous h) (hs : Subquadratic h)
    (hg : ∀ n, Continuous (g n)) (hu : ∀ n, Subquadratic (g n))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2)) :
    StrongLimit (fun n => liftedMotion S (g n)) atTop (liftedMotion S h) := by
  have hp : StrongLimit (fun _ : ℕ => (S.flow (quad 1) 1)⁻¹) atTop (S.flow (quad 1) 1)⁻¹ :=
    fun _ => tendsto_const_nhds
  apply hp.mul
  refine flow_limit hr hd (hs.lift hc one_pos) (fun n => (hu n).lift (hg n) one_pos) ?_ 1
  intro ε hε
  filter_upwards [he ε hε] with n hn
  intro x
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  exact hn x

theorem conjugate_fix_of_limit (D : CutData K.system)
    (hc : Continuous h) (hs : Subquadratic h)
    (hg : ∀ n, Continuous (g n)) (hu : ∀ n, Subquadratic (g n))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2)) :
    ∃ U : ℕ → Motion H, ToIdentity U atTop ∧ (∀ n, U n G.vacuum = G.vacuum) ∧
      ∀ n, conjugate (U n) (oppositeCut G.net h) = oppositeCut G.net (g n) := by
  let v := liftedMotion K.system h
  let w n := liftedMotion K.system (g n)
  have hv : StrongLimit (fun _ : ℕ => v⁻¹) atTop v⁻¹ := fun _ => tendsto_const_nhds
  have hw : StrongLimit w atTop v := lifted_limit K.realized D.strong hc hs hg hu he
  refine ⟨fun n => w n * v⁻¹, ?_, ?_, ?_⟩
  · have hl := hw.mul hv
    rw [mul_inv_cancel] at hl
    exact hl
  · intro n
    have hv' : v G.vacuum = G.vacuum := lifted_fixes K.system hc hs
    rw [LinearIsometryEquiv.coe_mul,Function.comp_apply,inverse_fixes v hv']
    exact lifted_fixes K.system (hg n) (hu n)
  intro n
  have ha : K.system.net.cut h = conjugate v (K.system.net.cut 0) :=
    K.system.cut_unbounded hs hc one_pos
  have hb : K.system.net.cut (g n) = conjugate (w n) (K.system.net.cut 0) :=
    K.system.cut_unbounded (hu n) (hg n) one_pos
  change conjugate _ (K.system.net.alg (opposite h)) = K.system.net.alg (opposite (g n))
  rw [← D.dual hc hs,← D.dual (hg n) (hu n),← conjugate_commutant,ha,hb,
    conjugate_mul,conjugate_inv]

theorem conjugate_of_limit (D : CutData K.system)
    (hc : Continuous h) (hs : Subquadratic h)
    (hg : ∀ n, Continuous (g n)) (hu : ∀ n, Subquadratic (g n))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2)) :
    ∃ U : ℕ → Motion H, ToIdentity U atTop ∧
      ∀ n, conjugate (U n) (oppositeCut G.net h) = oppositeCut G.net (g n) := by
  obtain ⟨U,hU,_,hU'⟩ := conjugate_fix_of_limit D hc hs hg hu he
  exact ⟨U,hU,hU'⟩

end UniqueCFT.Entropy.Pressure.Budget
end
