module

public import UniqueCFT.Lattice.Contact.Chart
public import UniqueCFT.Lattice.Contact.Trace
public import UniqueCFT.Lattice.Mirror.Single

/-! Transfer a single mirror-odd boundary test from large ordinary
boxes to the same local window in a general network. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open RandomCurrent RandomCurrent.Graph
open IsingI BoxHit Harnack Filter

variable {t N : ℕ} {ν : CriticalState} {C : ℝ}

/-- A centered patch inside a larger ordinary cube. -/
def boxPatch (hN : t ≤ N) :
    Patch (coupling (graph (box N))) (Wall.J (box t)) (shell t) where
  vertex := {
    toFun i := ⟨i.val, mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp i.property).trans hN)⟩
    inj' i j h := Subtype.ext (congrArg (fun x : ↥(box N) => x.val) h) }
  internal i j := by rw [grid_coupling_eq_wall]; rfl
  cut i hi y hy := by
    have h₁ : latticeRadius i.val < t :=
      lt_of_le_of_ne (mem_box_iff_latticeRadius_le.mp i.property)
        (Ne.symm (mt (mem_shell i).mpr hi))
    have h₂ : t < latticeRadius y.val :=
      lt_of_not_ge fun he => hy ⟨⟨y.val, mem_box_iff_latticeRadius_le.mpr he⟩, rfl⟩
    apply Harnack.cut 0 t
    · rw [sub_zero]; exact h₁
    · simpa using h₂

theorem mass_eq_weight {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (σ : V → Bool) :
    mass (coupling g) 0 σ = Mirror.weight g Finset.univ σ := by
  rw [mass_coupling]
  have he : g.edges Finset.univ = Finset.univ := by ext; simp
  simp only [Mirror.weight, action, he, FiniteSpin.boltzmann, FiniteSpin.edgeExponents,
    FiniteSpin.monomial_add, RandomCurrent.monomial_single]

private theorem boundary_indicator (hN : t ≤ N) (η : ↥(shell t) → Bool) :
    Mirror.OnShell t (fun σ => if (boxPatch hN).record σ = η then 1 else 0) := by
  intro σ τ h
  have he : (boxPatch hN).record σ = (boxPatch hN).record τ := by
    funext i
    exact h ((boxPatch hN).vertex i.val) ((mem_shell _).mp i.property)
  simp only [he]

theorem step_in_box (ht : 0 < t) (i : Fin 3) : (Pi.single i 1 : Site) ∈ box t := by
  apply mem_box_iff_latticeRadius_le.mpr
  refine Finset.sup_le fun j _ => ?_
  simp only [Pi.single_apply]
  split <;> omega

def plusStep (ht : 0 < t) (i : Fin 3) : ↥(box t) := ⟨Pi.single i 1, step_in_box ht i⟩

def minusStep (ht : 0 < t) (i : Fin 3) : ↥(box t) :=
  ⟨-Pi.single i 1, mem_box_iff_latticeRadius_le.mpr (by
    simpa [latticeRadius] using mem_box_iff_latticeRadius_le.mp (step_in_box ht i))⟩

theorem flip_step (ht : 0 < t) (hN : t ≤ N) (i : Fin 3) :
    (foldedBox N i).flip ((boxPatch hN).vertex (plusStep ht i)) =
      (boxPatch hN).vertex (minusStep ht i) := by
  apply Subtype.ext
  rw [foldedBox_flip_val]
  change reflectSite i (Pi.single i 1) = -(Pi.single i 1 : Site)
  ext j
  by_cases hj : j = i <;> simp [reflectSite, hj]

private theorem pinned_of_spinAvg {V E B : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {K : B → B → ℝ} {S : Finset B}
    {g : RandomCurrent.Graph V E} (e : Patch (coupling g) K S)
    (η : ↥S → Bool) (F : (V → Bool) → ℝ) {A : ℝ}
    (h : |spinAvg (fun σ => Mirror.weight g Finset.univ σ *
      (F σ * (if e.record σ = η then 1 else 0)))| ≤ A * spinAvg (fun σ =>
        Mirror.weight g Finset.univ σ * |if e.record σ = η then 1 else 0|)) :
    |e.pinned η F| ≤ A * e.pinned η (fun _ => 1) := by
  have hp : 0 < (2 : ℝ) ^ Fintype.card V := by positivity
  rw [spinAvg, spinAvg, abs_div, abs_of_pos hp, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hp] at h
  have hu : (Finset.univ : Finset (V → Bool)) = @Finset.univ _
      (@Pi.instFintype V (fun _ => Bool) (fun i j => Classical.propDecidable (i = j))
        inferInstance (fun _ => Bool.fintype)) := by ext; simp
  rw [hu] at h
  simpa only [Patch.pinned, mass_eq_weight, mul_ite, mul_one, mul_zero, apply_ite abs,
    abs_one, abs_zero] using h

/-- Transfer the mirror estimate to each complete boundary pattern. -/
theorem single_pinned (ht : 0 < t) (h : Mirror.SingleBoundary ν C t) (i : Fin 3) :
    ∃ (N : ℕ) (hN : t ≤ N), ∀ η,
      |(boxPatch hN).pinned η (fun τ =>
        sgn (τ ((boxPatch hN).vertex (plusStep ht i))) -
        sgn (τ ((boxPatch hN).vertex (minusStep ht i))))| ≤
      C * Real.sqrt (density ν t) / (t : ℝ) * (boxPatch hN).pinned η (fun _ => 1) := by
  obtain ⟨N, hN, hmain⟩ := ((eventually_ge_atTop t).and (h i)).exists
  refine ⟨N, hN, fun η => ?_⟩
  have hw := hmain ((boxPatch hN).vertex (plusStep ht i)) rfl _ (boundary_indicator hN η)
  rw [flip_step] at hw
  exact pinned_of_spinAvg (boxPatch hN) η _ hw

/-- Uniform one-step estimate in an arbitrary external network, with
the outside endpoint cost kept separate. -/
theorem mirror_step {V : Type*} [Fintype V] {J : V → V → ℝ} {a : Site → V}
    {o : Site} {x : V} {M : ℝ} (ht : 0 < t) (h : Mirror.SingleBoundary ν C t)
    (H : Intact J a o t) (hx : Outside a o t x)
    (hM : ∀ η, |H.patch.pinned η (fun σ => sgn (σ x))| ≤ M * H.patch.pinned η (fun _ => 1))
    (i : Fin 3) :
    |correlation J 0 x (a (o + Pi.single i 1)) - correlation J 0 x (a (o - Pi.single i 1))| ≤
      M * (C * Real.sqrt (density ν t) / (t : ℝ)) := by
  obtain ⟨N, hN, hA⟩ := single_pinned ht h i
  rw [sub_eq_add_neg o]
  exact H.patch.correlation_difference (boxPatch hN) (hx.not_mem_patch H)
    (plusStep ht i) (minusStep ht i) hM hA

end UniqueCFT.Contact
end
