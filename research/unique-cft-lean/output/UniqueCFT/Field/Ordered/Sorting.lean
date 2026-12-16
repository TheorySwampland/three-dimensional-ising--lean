module

public import UniqueCFT.Field.Ordered.Gram
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.Linarith

/-! Strict temporal ordering of small product windows. Any permutation
of the factors represents the same random variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Set Metric Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {n : ℕ}

def Sortable (f : Fin n → RealTest) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j, i < j → ∀ x ∈ tsupport (⇑(f (e i))),
    ∀ y ∈ tsupport (⇑(f (e j))), x 0 < y 0

theorem sortable_mem (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : Fin n → RealTest} (hc : ∀ i, HasCompactSupport (⇑(f i)))
    (hp : ∀ i, ∀ x ∈ tsupport (⇑(f i)), 0 < x 0) (h : Sortable f) :
    monomial hμ f ∈ vectors hμ := by
  obtain ⟨e, he⟩ := h
  let u : OrderedTest n := ⟨fun i => f (e i), fun i => hc _, fun i => hp _, he⟩
  refine ⟨n, u, ?_⟩
  apply Lp.ext
  filter_upwards [monomial_ae hμ f, u.vector_ae hμ] with ω h₁ h₂
  rw [h₁, h₂, eval]
  exact congrArg Complex.ofReal (Equiv.prod_comp e (fun i => ω (f i))).symm

theorem sort_time {x : Config 2 n} (hx : Function.Injective (fun i => x i 0)) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (fun i => x (e i) 0) := by
  let t (i : Fin n) := x i 0
  let e : Fin n ≃ range t := Equiv.ofInjective t hx
  let s : Fin n ≃o range t :=
    monoEquivOfFin _ ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
  refine ⟨s.toEquiv.trans e.symm, ?_⟩
  intro i j hij
  have he (v : range t) : t (e.symm v) = v.val := congrArg Subtype.val (e.apply_symm_apply v)
  change t (e.symm (s i)) < t (e.symm (s j))
  rw [he, he]
  exact s.strictMono hij

theorem eventually_sortable {x : Config 2 n} (hx : Function.Injective (fun i => x i 0))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ f : Fin n → RealTest, (∀ i, f i (x i) ≠ 0) →
      (∀ i, ∃ y, tsupport (⇑(f i)) ⊆ closedBall y (r j)) → Sortable f := by
  obtain ⟨e, he⟩ := sort_time (x := x) hx
  have ht : ∀ᶠ j in atTop, ∀ i k : Fin n, i < k → 4 * r j < x (e k) 0 - x (e i) 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hik : i < k
    · exact ((hr.const_mul 4).eventually_lt_const
        (by simpa using sub_pos.mpr (he hik) : 4 * 0 < x (e k) 0 - x (e i) 0)).mono
        fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hik h).elim
  filter_upwards [ht] with j hj f hf hs
  have hb (i : Fin n) (u : Point 2) (hu : u ∈ tsupport (⇑(f i))) :
      |u 0 - x i 0| ≤ 2 * r j := by
    obtain ⟨y, hy⟩ := hs i
    rw [← Real.dist_eq, two_mul]
    exact (dist_le_pi_dist u (x i) 0).trans ((dist_triangle u y (x i)).trans
      (add_le_add (mem_closedBall.mp (hy hu))
        ((dist_comm _ _).le.trans (mem_closedBall.mp (hy (subset_tsupport _ (hf i)))))))
  refine ⟨e, fun i k hik u hu v hv => ?_⟩
  linarith only [hj i k hik, (abs_le.mp (hb (e i) u hu)).2, (abs_le.mp (hb (e k) v hv)).1]

end UniqueCFT.OrderedTest
end
