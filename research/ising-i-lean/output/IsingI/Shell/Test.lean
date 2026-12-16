module

public import IsingI.Shell.Probe
public import IsingI.Shell.Geometry
import IsingI.Shell.Mirror
import IsingI.Shell.Monotone

/-! Turn a single point with large magnetization into a normalized
probe on all sufficiently large finite free domains. -/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid BoxHit Filter
open WireBound

variable {o x y : Site} {r s : ℕ} {t ε : ℝ}

theorem Reflection.lift (h : Reflection o r x y) (ht : 0 ≤ t) (T : Finset Site) :
    ∃ U : Finset Site, mag t T o r x ≤ mag t U o r y := by
  induction h generalizing T with
  | coord x i a ha l hl => exact mirror_coord t ht T o r x i a ha l hl
  | diag x i j hij a b ha hb l hl => exact mirror_diag t ht T o r x i j hij a b ha hb l hl
  | trans _ _ h₁ h₂ =>
    obtain ⟨S, hS⟩ := h₁ T
    obtain ⟨U, hU⟩ := h₂ S
    exact ⟨U, hS.trans hU⟩

/-- The finitely many mirror comparisons may use different finite
volumes. Take a common upper tail of the directed set of domains. -/
theorem high_sites {T : Finset Site} (ht : 0 ≤ t) (hrs : r ≤ s)
    (hx : latticeRadius (x-o) = 16*s) :
    ∀ᶠ U : Finset Site in atTop, ∃ S : Finset ↥U, s^3 ≤ S.card ∧
      ∀ i ∈ S, 3*r < latticeRadius (i.val - o) ∧ mag t T o r x ≤ mag t U o r i.val := by
  obtain ⟨y, hy, hmove⟩ := spread hrs hx
  have hlarge : ∀ᶠ U : Finset Site in atTop, ∀ v,
      y v ∈ U ∧ mag t T o r x ≤ mag t U o r (y v) := by
    refine eventually_all.mpr fun v => ?_
    obtain ⟨D, hD⟩ := (hmove v).2.lift ht T
    filter_upwards [eventually_ge_atTop D, eventually_ge_atTop ({y v} : Finset Site)]
      with U hDU hv
    exact ⟨hv (Finset.mem_singleton_self _), hD.trans (mag_mono ht hDU o r _)⟩
  filter_upwards [hlarge] with U hU
  let f (v : Fin s × Fin s × Fin s) : ↥U := ⟨y v, (hU v).1⟩
  have hf : Function.Injective f := fun _ _ he =>
    hy (congrArg (fun i : ↥U => i.val) he)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact le_of_eq (by ring)
  · intro i hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨(hmove v).1, (hU v).2⟩

/-- Failed pointwise control creates a probe without any dependence of
the constants on the size of the ambient domain. -/
theorem test (ν : CriticalState) {T : Finset Site} (ht : 0 ≤ t)
    (hs : 0 < s) (hrs : r ≤ s) (hx : latticeRadius (x-o) = 16*s)
    (hhigh : ε * Real.sqrt (density ν (16*s)) ≤ mag t T o r x) :
    ∀ᶠ U : Finset Site in atTop, ∃ f : ↥U → ℝ, Probe (Harnack.coupling (graph U))
      (boxField t U o r) {i : ↥U | latticeRadius (i.val - o) ≤ 3*r}
      rowCost ε (Real.sqrt (density ν (16*s))) f := by
  filter_upwards [high_sites (T := T) ht hrs hx] with U hU
  obtain ⟨S, hS, h⟩ := hU
  apply probe_of_sites ν hs S hS
  intro i hi
  exact ⟨(h i hi).1, (hhigh.trans (h i hi).2).trans_eq (mag_of_mem t o r i.property)⟩

end IsingI.Shell
end
