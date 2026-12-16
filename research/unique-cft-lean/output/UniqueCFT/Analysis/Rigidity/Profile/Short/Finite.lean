module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Projected

/-! An arbitrary finite set of retained energies can be used without
requiring any boundedness or enumeration of the remaining spectrum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set Filter

variable {ι α V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : α → Type*} [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
    {b d M : ℕ} {S : Set (Config ι)} {i : ι}
    (K : Projection b (separation (Option ι)) V)
    (T : ∀ a, Projection b (separation ι) (W a →L[ℝ] V))
    (G : ∀ a, Projection b (radial (Fin 3)) (W a))

def difference (D : Finset α) (i : ι) (n : ℕ) (z : Nodes ι) :=
  K.entry n z - ∑ a ∈ D, (T a).entry n (dropGrid z) ((G a).entry n (gapGrid i z))

theorem finite_expansion (D : Finset α) (hS : IsCompact S)
    (hδ : S ⊆ (separation ι).region) (hd : 0 < d)
    (h : ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ᶠ j in zone b d S i r,
      ‖difference K T G D i (level d j.1) j.2.2‖ ≤ B/(scale b j)^(d*M)) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ s : Vector, 0 < ‖s‖ → ‖s‖ < r →
      ‖K.value (extend x (place x i+s)) -
        ∑ a ∈ D, (T a).value x ((G a).value s)‖ ≤ C*‖s‖^M := by
  classical
  let U : ∀ a : ↥D, Projection b (separation ι) (W a →L[ℝ] V) := fun a => T a
  let Y : ∀ a : ↥D, Projection b (radial (Fin 3)) (W a) := fun a => G a
  have he : Projection.OnGrid (W := fun a : ↥D => W a) K U Y d M S i := by
    obtain ⟨r,B,hr,hB,hb⟩ := h
    refine ⟨r,B,hr,hB,?_⟩
    filter_upwards [hb] with j hj
    unfold difference at hj
    rw [←Finset.sum_coe_sort D (fun a => (T a).entry (level d j.1) (dropGrid j.2.2)
      ((G a).entry (level d j.1) (gapGrid i j.2.2)))] at hj
    exact hj
  obtain ⟨r,C,hr,hC,hb⟩ :=
    Projection.expansion_of_grid (W := fun a : ↥D => W a) K U Y hS hδ hd he
  refine ⟨r,C,hr,hC,fun x hx s hs ht => ?_⟩
  rw [←Finset.sum_coe_sort D (fun a => (T a).value x ((G a).value s))]
  exact hb x hx s hs ht

end UniqueCFT.Rigidity.Profile.Short
end
