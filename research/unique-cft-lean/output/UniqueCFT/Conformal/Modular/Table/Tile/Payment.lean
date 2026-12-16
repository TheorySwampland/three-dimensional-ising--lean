module

public import UniqueCFT.Conformal.Modular.Table.Tile.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A comparison criterion for the modified cap rate. The bent and
flat payments can use any common smaller guarded pair at each length.
No sign restriction is imposed on their difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Entropy.Pulse Entropy.PulseWord.Algebra Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H}
    {R h τ k b B a c : ℝ} {s : Speed R h τ k} {f : Profile} {m : ℕ} {t : Finset ℕ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω}

def Payment (r : RailSchedule N Ω R) (v : Vacuum Ω) (l : Layout s f m t)
    (upper lower : ℝ) : Prop :=
  let d := r.scale v s
  let i := d.reference (duration_nonneg s.step.le (long m))
  let j := l.pair
  ∃ z, z ≤ i ∧ z ≤ j ∧ (d.family _).cost z j ≤ upper ∧ lower ≤ (d.family _).cost z i

theorem Payment.bound {l : Layout s f m t} (p : Payment r v l a c) :
    l.signed r v ≤ a - c := by
  obtain ⟨z,hi,hj,hu,hl⟩ := p
  rw [Layout.signed, RailFamily.signed_eq _ v hi hj]
  exact sub_le_sub hu hl

def length (B h : ℝ) (M : ℕ) := 4 * (repetitions B h M : ℝ) * h

theorem Modified.of_rate
    (hp : ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop,
      ∀ l : Layout s f (repetitions B h M) (places B h M),
        ∃ u c : ℝ, Payment r v l u c ∧ (u - c) / length B h M ≤ b + ε) :
    Modified r v s B f b := by
  intro ε hε
  refine (hp ε hε).mono fun M hm l => ?_
  obtain ⟨u,c,p,he⟩ := hm l
  have hh := s.step
  exact (div_le_div_of_nonneg_right p.bound (by unfold length; positivity : 0 ≤ length B h M)).trans he

theorem Modified.of_payment {upper lower : ℕ → ℝ}
    (hu : Tendsto (fun M => upper M / length B h M) atTop (𝓝 a))
    (hl : Tendsto (fun M => lower M / length B h M) atTop (𝓝 c))
    (he : a-c ≤ b)
    (hp : ∃ᶠ M : ℕ in atTop, ∀ l : Layout s f (repetitions B h M) (places B h M),
      Payment r v l (upper M) (lower M)) : Modified r v s B f b := by
  refine Modified.of_rate fun ε hε => ?_
  have hh := (hu.sub hl).eventually_le_const (he.trans_lt (lt_add_of_pos_right b hε))
  exact (hp.and_eventually hh).mono fun M hm l =>
    ⟨_,_,hm.1 l, by rw [sub_div]; exact hm.2⟩

end UniqueCFT.Modular.Table.Tile
end
