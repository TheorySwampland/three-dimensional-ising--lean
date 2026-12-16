module

public import UniqueCFT.Conformal.Domain.Edge
public import UniqueCFT.Conformal.Domain.Power

/-! Tube continuation of three future-directed translations. The product
at three equal imaginary times is the heat operator in the time direction.
The location of the two real boundary boxes is allowed to vary across the
window and between the algebra and its commutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Complex
open scoped Real ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A one-parameter translation continued to the upper half-plane. -/
structure TubeAxis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  act : ℂ → E →L[ℂ] E
  upper : ∀ x, UpperBound (fun z => act z x) ‖x‖

theorem TubeAxis.contract (G : TubeAxis E) {z : ℂ} (hz : 0 ≤ z.im) (x : E) :
    ‖G.act z x‖ ≤ ‖x‖ := (G.upper x).bound z hz

theorem UpperBound.mono {F : ℂ → E} {A B : ℝ} (h : UpperBound F A) (hab : A ≤ B) :
    UpperBound F B :=
  ⟨h.hol, h.cont, fun z hz => (h.bound z hz).trans hab⟩

variable [CompleteSpace E] {U : OneParameterUnitaryGroup E} {M : ModularAction E}

/-- Three axes whose sum is the time direction at scale h. -/
structure Tube (S : Heat U) (h : ℝ) where
  first : TubeAxis E
  second : TubeAxis E
  third : TubeAxis E
  diagonal : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ x,
    first.act (vertical u) (second.act (vertical u) (third.act (vertical u) x)) =
      S.T (h * u) x

variable {S : Heat U} {P : Resolution M} {h B d R : ℝ}
variable {x y : E} {f : ℝ → ℝ} {D D' : Set (E × E)}

namespace Tube

variable (G : Tube S h)

/-- Translate the original vector along the physical time window before
applying three complex translations. -/
def orbit (x : E) (s : ℝ) (a b c : ℂ) :=
  G.first.act a (G.second.act b (G.third.act c (U.U (h * s) x)))

theorem bounded (hx : ‖x‖ ≤ B) (s : ℝ) : TubeBound (G.orbit x s) B := by
  have hb : ‖U.U (h * s) x‖ ≤ B := (norm_orbit U _ _).le.trans hx
  constructor
  · intro b c
    exact (G.first.upper _).mono ((G.second.contract (by simp : 0 ≤ (b : ℂ).im) _).trans
      ((G.third.contract (by simp : 0 ≤ (c : ℂ).im) _).trans hb))
  · intro a c ha
    have hv := (G.second.upper _).mono
      ((G.third.contract (by simp : 0 ≤ (c : ℂ).im) _).trans hb)
    exact hv.map (G.first.act (vertical a)) (G.first.contract (by simpa using ha.le))
  · intro a b ha hb'
    have hv := ((G.third.upper _).mono hb).map (G.second.act (vertical b))
      (G.second.contract (by simpa using hb'.le))
    exact hv.map (G.first.act (vertical a)) (G.first.contract (by simpa using ha.le))

/-- Real localizations in the algebra and in its commutant for a whole
window. The directions, width and local observable are fixed here. -/
def LocalBoxes (D D' : Set (E × E)) (x y : E) (f : ℝ → ℝ) (d R : ℝ) : Prop :=
  ∀ s ∈ tsupport f, EdgeBox D (G.orbit x s) (G.orbit y s) d R ∧
    EdgeBox D' (G.orbit x s) (G.orbit y s) d R

variable {G}

theorem LocalBoxes.thermal (hl : G.LocalBoxes D D' x y f d R)
    (Q : Split P) (hm : EdgeBound Q.minus D) (hp : EdgeBound Q.plus D')
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hd : 0 < d) (hR : 0 < R) :
    ThermalTail P S f h x B (π * (intervalRate d R)^3) := by
  intro n s hs u hu hu'
  have hs₁ := G.bounded hx s
  have hs₂ := G.bounded hy s
  have ha := hp.tube Q.plus_bound hs₁ hs₂ (hl s hs).2 hd hR hu hu' n
  have hb := hm.tube Q.minus_bound hs₁ hs₂ (hl s hs).1 hd hR hu hu' n
  rw [orbit, G.diagonal u hu hu'] at ha hb
  rw [Q.high_eq]
  exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

/-- Locality at both real boxes controls the modular generator of the
smoothed vector. The bound uses the larger of the two vacuum norms. -/
theorem LocalBoxes.modular_window (hl : G.LocalBoxes D D' x y f d R)
    (Q : Split P) (hm : EdgeBound Q.minus D) (hp : EdgeBound Q.plus D')
    (hd : 0 < d) (hR : 0 < R) (hh : 0 < h)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    M.DifferentiableVector (window U f h x) ∧
    ‖M.J (window U f h x)‖ ≤ modularCost (π * (intervalRate d R)^3) f * max ‖x‖ ‖y‖ := by
  have ht := hl.thermal Q hm hp (le_max_left _ _) (le_max_right _ _) hd hR
  exact ht.modular_window hf hc hh (le_max_left _ _) (mul_pos Real.pi_pos
    (pow_pos (intervalRate_pos hd hR) _))

end Tube
end UniqueCFT.Diamond.Domain
end
