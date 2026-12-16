module

public import UniqueCFT.Analysis.Rigidity.RealPreparation.Roots
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Linarith

/-! Sliding the real argument to the real part of a nearest root
costs at most the root of the initial height. During the slide all
complex root distances grow by a factor of at most two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.RealPreparation

open Polynomial Set
open scoped Classical

variable {p : ℝ[X]} {n : ℕ} {r : Fin n → ℂ} {x y : ℝ} {z : ℂ}

theorem re_gap (x : ℝ) (z : ℂ) : |x-z.re| ≤ ‖(x:ℂ)-z‖ := by
  simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm ((x:ℂ)-z)

theorem slide (h : y ∈ uIcc x z.re) {w : ℂ} (hw : ‖(x:ℂ)-z‖ ≤ ‖(x:ℂ)-w‖) :
    ‖(y:ℂ)-w‖ ≤ 2*‖(x:ℂ)-w‖ := by
  have hh : ‖(y:ℂ)-(x:ℂ)‖ ≤ ‖(x:ℂ)-w‖ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (Real.dist_left_le_of_mem_uIcc h).trans ((re_gap x z).trans hw)
  rw [two_mul]
  exact (show ‖(y:ℂ)-w‖ ≤ ‖(y:ℂ)-(x:ℂ)‖ + ‖(x:ℂ)-w‖ by
    simpa only [dist_eq_norm] using dist_triangle (y:ℂ) (x:ℂ) w).trans
      (add_le_add_left hh _)

theorem RootList.nearest (hr : RootList p r) (hn : 0 < n) (x : ℝ) :
    ∃ i, (∀ j, ‖(x:ℂ)-r i‖ ≤ ‖(x:ℂ)-r j‖) ∧
      ‖(x:ℂ)-r i‖^n ≤ |p.eval x| ∧
      ∀ y ∈ uIcc x (r i).re, |p.eval y| ≤ 2^n * |p.eval x| := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image
    (fun j => ‖(x:ℂ)-r j‖) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  refine ⟨i,fun j => hi j (Finset.mem_univ _),?_,?_⟩
  · rw [hr.eval_eq]
    have h : (∏ _j : Fin n, ‖(x:ℂ)-r i‖) ≤ ∏ j, ‖(x:ℂ)-r j‖ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hi
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  exact fun _ hy => hr.compare hr (fun j => slide hy (hi j (Finset.mem_univ _)))

theorem nearest_root (p : ℝ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (x : ℝ) :
    ∃ z : ℂ, aeval z p = 0 ∧ ‖(x:ℂ)-z‖^p.natDegree ≤ |p.eval x| ∧
      ∀ y ∈ uIcc x z.re, |p.eval y| ≤ 2^p.natDegree * |p.eval x| := by
  obtain ⟨r,hr⟩ := roots_exist hp
  obtain ⟨i,_,he⟩ := hr.nearest hn x
  exact ⟨r i,hr.root i,he⟩

end UniqueCFT.Rigidity.RealPreparation
end
