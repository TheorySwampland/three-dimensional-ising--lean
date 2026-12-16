module

public import UniqueCFT.Lattice.Report.Renewal

/-! An exact infinite sequence of finite-letter block transforms. The
starting width, block ratio, slot schedule and gain policy are fixed
before iterating. Every physical state stays in the same admissible
neighborhood and therefore has a full conditional specification. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {δ : ℝ}

/-- Width after the prescribed number of equal block steps. -/
def scale (s n : ℕ) : ℕ → ℕ
  | 0 => s
  | k+1 => scale s n k * n

theorem scale_eq (s n k : ℕ) : scale s n k = s * n ^ k := by
  induction k with
  | zero => simp [scale]
  | succ k ih => rw [scale, ih, pow_succ, Nat.mul_assoc]

/-- An actual infinite orbit. The marginalized instrument at each
step is precisely the finite-letter update of its predecessor. -/
structure Orbit (P : Protocol ν p) (s n : ℕ) where
  ratio : 0 < n
  state : ∀ k, Allowed P (scale s n k)
  gain : ℕ → ℝ
  follows : ∀ k, (state k).Follows (state (k+1)) ratio (gain k)

theorem Orbit.specification (O : Orbit P s n) (k : ℕ) :
    FullSpecification (O.state k).copies ν := (O.state k).specification

namespace Protocol.Ready

variable (h : P.Ready n δ) (gain : ∀ m, Allowed P m → ℝ)
  (hg : ∀ m, ∀ W : Allowed P m, |gain m W / W.referenceGain n - 1| ≤ δ)
  (slot : ∀ m : ℕ, 0 < m → P.menu.I)
  (hi : ∀ m : ℕ, ∀ hm : 0 < m, P.applicable (m*n) (slot m hm))

def step (W : Allowed P s) : Allowed P (s*n) :=
  W.advance (hi s W.pos) (h.fits _) (h.accepts s W _ (hi s W.pos) _ (hg s W))

def iterate (W : Allowed P s) : ∀ k, Allowed P (scale s n k)
  | 0 => W
  | k+1 => h.step gain hg slot hi (iterate W k)

def run (W : Allowed P s) : Orbit P s n where
  ratio := h.width
  state := h.iterate gain hg slot hi W
  gain k := gain _ (h.iterate gain hg slot hi W k)
  follows k := by
    let V := h.iterate gain hg slot hi W k
    exact V.advance_follows h.width (hi _ V.pos) (h.fits _)
      (h.accepts _ V _ (hi _ V.pos) _ (hg _ V))

include h hg in
/-- Choose the same schedule on every trajectory, independently of
the preceding reports, while allowing adaptive gains. -/
theorem exists_run (W : Allowed P s) :
    ∃ O : Orbit P s n, O.state 0 = W ∧ ∀ k, O.gain k = gain _ (O.state k) := by
  choose j hj using h.available
  exact ⟨h.run gain hg j hj W, rfl, fun _ => rfl⟩

include h in
theorem reference (W : Allowed P s) :
    ∃ O : Orbit P s n, O.state 0 = W ∧ ∀ k, O.gain k = (O.state k).referenceGain n := by
  apply h.exists_run (fun _ V => V.referenceGain n) _ W
  intro m V
  rw [div_self (h.positive m V).ne', sub_self, abs_zero]
  exact h.tolerance.le

end Protocol.Ready

theorem Protocol.eventually_orbit (P : Protocol ν p) :
    ∀ᶠ n in atTop, ∀ᶠ s in atTop, Nonempty (Orbit P s n) := by
  obtain ⟨_, _, h⟩ := P.eventually_ready
  filter_upwards [h] with n hn
  filter_upwards [P.late] with s hs
  obtain ⟨i, hi⟩ := hs
  obtain ⟨O, _, _⟩ := hn.reference (Allowed.initial hi)
  exact ⟨O⟩

end UniqueCFT.Report
end
