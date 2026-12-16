module

public import UniqueCFT.Lattice.Report.LogRatio
public import UniqueCFT.Lattice.Report.UniformConditional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! It suffices to settle the rooted log-ratio on finitely modified
constant tables. This criterion is equivalent to ordinary convergence
of letter laws, and to uniform convergence of the rooted function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D
open Allowed (evaluation)
open Instrument (entry overwrite)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {O : Orbit P s n} {a : P.menu.A}

def RootLimit (O : Orbit P s n) (a : P.menu.A) : Prop :=
  ∀ x : Site → P.menu.A, (∃ S : Finset Site, ∀ j, j ∉ S → x j = a) →
    ∃ c : ℝ, Tendsto (fun k => (O.state k).q a x) atTop (𝓝 c)

theorem RootLimit.settlesOn (h : O.RootLimit a) : O.SettlesOn (fun _ => a) := by
  rintro S ⟨i, y, b⟩
  let x := overwrite S (fun _ => a) y
  refine Law.tendsto_of_logRatio (u := fun k => (O.state k).conditional i.val x) a ?_ b
  intro c
  have he : ∃ D : Finset Site, ∀ j, j ∉ D → evaluation i.val x c j = a := by
    refine ⟨insert 0 (S.image (· - i.val)), ?_⟩
    intro j hj
    have hj' : j ≠ 0 := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
    have hx : j + i.val ∉ S := fun h => hj (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j + i.val, h, add_sub_cancel_right _ _⟩)))
    rw [evaluation, Function.update_of_ne hj']
    simp only [x, overwrite, dite_eq_right hx]
  obtain ⟨m, hm⟩ := h _ he
  exact ⟨m, hm.congr fun k => (O.state k).q_evaluation a i.val x c⟩

theorem RootLimit.converges (h : O.RootLimit a) : O.Converges := h.settlesOn.converges

theorem Settles.log_uniform (h : O.Settles) (a : P.menu.A) :
    TendstoUniformly (fun k => (O.state k).q a)
      (fun x => (h.kernel 0 x).logRatio a (x 0)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let m := P.menu.floor / 2
  have hm : 0 < m := half_pos P.menu.pos
  have hd : 0 < ε * m / 4 := by positivity
  have he : ∀ᶠ k in atTop, ∀ b x, dist ((h.kernel 0 x).mass b)
      (((O.state k).conditional 0 x).mass b) < ε * m / 4 :=
    eventually_all.mpr fun b => Metric.tendstoUniformly_iff.mp (h.uniform 0 b) _ hd
  filter_upwards [he] with k hk x
  rw [Real.dist_eq]
  refine (Law.logRatio_gap _ _ hm (h.lower 0 x) ((O.state k).conditional_lower 0 x)
    (fun b => (Real.dist_eq _ _).symm.trans_le (hk b x).le) a (x 0)).trans_lt ?_
  field_simp
  linarith only [hε]

theorem rootLimit_iff (O : Orbit P s n) (a : P.menu.A) :
    O.RootLimit a ↔ O.Converges := by
  refine ⟨RootLimit.converges, fun h x _ => ?_⟩
  exact ⟨_, (h.settles.log_uniform a).tendsto_at x⟩

theorem uniform_root_iff (O : Orbit P s n) (a : P.menu.A) :
    (∃ q, TendstoUniformly (fun k => (O.state k).q a) q atTop) ↔ O.Converges := by
  refine ⟨?_, fun h => ⟨_, h.settles.log_uniform a⟩⟩
  rintro ⟨q,h⟩
  exact (rootLimit_iff O a).mp fun x _ => ⟨_, h.tendsto_at x⟩

end UniqueCFT.Report.Orbit
end
