module

public import StressTensor.IsingIII.RealTime.Word.Mixed

/-! Vertical boundary with the left vector kept free. The heat before
the first letter is retained until the boundary is taken, so a fixed
Euclidean prefix can be paired with the word without smearing it. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

open MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place)

section Edge

variable {d s t : Fin n → ℝ}

/-- The leading heat step is zero for an empty right word. -/
def firstTime : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _+1, d => d 0

/-- Outgoing increments for a vertical slice in absolute time coordinates. -/
def rightSteps (d : Fin n → ℝ) : Fin n → Tube.PointC :=
  Tube.after 0 (fun i => Kernel.delay (d i))

theorem firstTime_nonneg (hs : ∀ i, 0 < s i) (h₀ : ∀ i : Fin n, i.val = 0 → s i = d i) :
    0 ≤ firstTime d := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (hs 0).le.trans_eq (h₀ 0 rfl)

theorem firstTime_eq (h₀ : ∀ i : Fin n, i.val = 0 → s i = d i) :
    ∀ i : Fin n, i.val = 0 → s i = firstTime d := by
  intro i hi
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h : i = 0 := Fin.ext hi
    subst i
    exact h₀ 0 rfl

theorem rightSteps_eq (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n,
    t i + s ⟨i.val+1,hi⟩ = d ⟨i.val+1,hi⟩ - d i) :
    verticalGaps s t = rightSteps d := by
  funext i
  by_cases hi : i.val+1 < n
  · rw [verticalGaps, dite_eq_left hi, rightSteps, Tube.after, dite_eq_left hi,
      hg i hi, Kernel.delay_sub]
  · simp only [verticalGaps, rightSteps, Tube.after, hi, ↓reduceDIte]

variable {ι : Type*} {l : Filter ι} {u : ι → Fin n → ℝ}

theorem tendsto_firstTime (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun r => firstTime (u r)) l (𝓝 0) := by
  cases n with
  | zero => exact tendsto_const_nhds
  | succ n => exact tendsto_pi_nhds.mp hu 0

theorem tendsto_rightSteps (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun r => rightSteps (u r)) l (𝓝 0) := by
  have ht : Tendsto (fun r i => Kernel.delay (u r i)) l (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [Kernel.delay_zero, Pi.zero_apply, Function.comp_def] using
      (Kernel.delay_continuous.tendsto 0).comp (tendsto_pi_nhds.mp hu i)
  have he : Tube.after 0 (0 : ComplexConfig 2 n) = 0 := by
    funext i
    simp [Tube.after]
  have h := Tube.tendsto_after 0 ht
  rw [he] at h
  exact h

/-- The initial heat acts on the moving right word, before pairing
against any vector. This holds in every energy graph. -/
theorem right_graph (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))
    (hu : Tendsto u l (𝓝 0)) (hr : ∀ᶠ r in l, 0 ≤ firstTime (u r))
    (hc : ∀ᶠ r in l, ∀ i, rightSteps (u r) i ∈ Tube.closed) (k : ℕ) :
    Tendsto (fun r => Tube.power R k ((timeHeat R).T (firstTime (u r))
      (vector P f (rightSteps (u r))))) l (𝓝 (Tube.power R k (product P f))) := by
  have hz : ∀ i, (0 : Fin n → Tube.PointC) i ∈ Tube.closed := fun _ => Tube.closed_zero
  have hv := joint P hz (tendsto_const_nhds (x := f)) (tendsto_rightSteps hu) hc k
  have hd := (Kernel.delay_continuous.tendsto 0).comp (tendsto_firstTime hu)
  rw [Kernel.delay_zero] at hd
  have ht := Tube.tendsto_power_apply R Tube.closed_zero hd
    (hr.mono fun r h => Kernel.delay_closed h) (smooth P f hz)
    (hc.mono fun _ h => smooth P f h) k hv
  rw [Tube.Z_zero, vector_product] at ht
  refine ht.congr' (hr.mono fun r h => ?_)
  exact congrArg (Tube.power R k) (Tube.Z_heat R h _)

end Edge

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {mesh : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest}
    {ha : IsVanishingMesh mesh} (M : Unit.Model μ R p) (D : Source h p ha)
    {k m : ℕ} (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)
    (f : Fin n → 𝓢(Point 2, ℂ)) {s t : Fin n → ℝ}

/-- The actual ordered point product on the vacuum, including the
initial heat and with no choice of a left test vector. -/
def orbitVector (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u) (q : Config 2 n) : GNS.space R :=
  factors (fun u => orbitOp (fun y => Kernel.slot D M i j (e u) y (hs u) (ht u))) q
    (GNS.vacuum R)

theorem mixed_vector_integrable (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u) :
    Integrable (fun q => weight f q • orbitVector M D i j e hs ht q) := by
  have hA (u : Fin n) := slot_data M D i j (e u) (hs u) (ht u)
  choose K hK using fun u => (hA u).2.2
  exact integrable_orbit f (A := fun u y => Kernel.slot D M i j (e u) y (hs u) (ht u))
    (K := K) (fun u => (hA u).2.1) hK (GNS.vacuum R)

theorem mixed_bra_integrable (ξ : GNS.space R) (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u) :
    Integrable (fun q => weight f q * ⟪ξ, orbitVector M D i j e hs ht q⟫_ℂ) := by
  simpa only [innerSL_apply_apply, inner_smul_right] using
    (innerSL ℂ ξ).integrable_comp (mixed_vector_integrable M D i j e f hs ht)

theorem mixed_vector_integral (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u) {r : ℝ}
    (hr : 0 ≤ r) (h₀ : ∀ u : Fin n, u.val = 0 → s u = r) :
    (∫ q, weight f q • orbitVector M D i j e hs ht q) =
      (timeHeat R).T r (vector (fun u => Pinch.matrix M D i j (e u)) f (verticalGaps s t)) := by
  let P := fun u => Pinch.matrix M D i j (e u)
  have hA (u : Fin n) := slot_data M D i j (e u) (hs u) (ht u)
  choose K hK using fun u => (hA u).2.2
  have hv := ordered_integral_vector P f hs ht
    (A := fun u y => Kernel.slot D M i j (e u) y (hs u) (ht u))
    (K := K) (fun u => (hA u).1) (fun u => (hA u).2.1) hK (GNS.vacuum R)
  refine hv.symm.trans ?_
  cases n with
  | zero => exact (heat_vacuum R Diamond.time time_future hr).symm
  | succ n =>
    rw [ordered_vector P f hs ht (verticalGaps_closed hs ht) (verticalGaps_eq s t), h₀ 0 rfl]

theorem mixed_bra_integral (ξ : GNS.space R) (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u)
    {r : ℝ} (hr : 0 ≤ r) (h₀ : ∀ u : Fin n, u.val = 0 → s u = r) :
    (∫ q, weight f q * ⟪ξ, orbitVector M D i j e hs ht q⟫_ℂ) =
      ⟪ξ, (timeHeat R).T r (vector (fun u => Pinch.matrix M D i j (e u)) f
        (verticalGaps s t))⟫_ℂ := by
  rw [← mixed_vector_integral M D i j e f hs ht hr h₀,
    ← integral_inner (mixed_vector_integrable M D i j e f hs ht)]
  simp_rw [inner_smul_right]

/-- The left vector is arbitrary. It can in particular be made from
a fixed Euclidean prefix. Only the right letters are integrated. -/
theorem mixed_bra_boundary (ξ : GNS.space R) {ι : Type*} {l : Filter ι}
    {d : ι → Fin n → ℝ} {F : ι → Config 2 n → ℂ} (hd : Tendsto d l (𝓝 0))
    (hF : ∀ᶠ r in l, ∃ s t : Fin n → ℝ, ∃ (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u),
      (∀ u : Fin n, u.val = 0 → s u = d r u) ∧
      (∀ u : Fin n, ∀ hu : u.val+1 < n, t u + s ⟨u.val+1,hu⟩ = d r ⟨u.val+1,hu⟩ - d r u) ∧
      ∀ q, F r q = ⟪ξ, orbitVector M D i j e hs ht q⟫_ℂ) :
    Tendsto (fun r => ∫ q, weight f q * F r q) l
      (𝓝 ⟪ξ, product (fun u => Pinch.matrix M D i j (e u)) f⟫_ℂ) := by
  let P := fun u => Pinch.matrix M D i j (e u)
  have hr : ∀ᶠ r in l, 0 ≤ firstTime (d r) := by
    filter_upwards [hF] with r h
    obtain ⟨s, t, hs, ht, h₀, _, _⟩ := h
    exact firstTime_nonneg hs h₀
  have hc : ∀ᶠ r in l, ∀ i, rightSteps (d r) i ∈ Tube.closed := by
    filter_upwards [hF] with r h
    obtain ⟨s, t, hs, ht, _, hg, _⟩ := h
    rw [← rightSteps_eq hg]
    exact verticalGaps_closed hs ht
  have hv : Tendsto (fun r => (timeHeat R).T (firstTime (d r))
      (vector P f (rightSteps (d r)))) l (𝓝 (product P f)) :=
    right_graph P f hd hr hc 0
  refine ((tendsto_const_nhds (x := ξ)).inner (𝕜 := ℂ) hv).congr' ?_
  filter_upwards [hF] with r h
  obtain ⟨s, t, hs, ht, h₀, hg, he⟩ := h
  rw [← rightSteps_eq hg,
    ← mixed_bra_integral M D i j e f ξ hs ht (firstTime_nonneg hs h₀) (firstTime_eq h₀)]
  simp_rw [he]

theorem mixed_bra_ray (ξ : GNS.space R) (c : Fin n → ℝ) {F : ℝ → Config 2 n → ℂ}
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s t : Fin n → ℝ,
      ∃ (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u),
      (∀ u : Fin n, u.val = 0 → s u = ε * c u) ∧
      (∀ u : Fin n, ∀ hu : u.val+1 < n, t u + s ⟨u.val+1,hu⟩ =
        ε * c ⟨u.val+1,hu⟩ - ε * c u) ∧
      ∀ q, F ε q = ⟪ξ, orbitVector M D i j e hs ht q⟫_ℂ) :
    Tendsto (fun ε => ∫ q, weight f q * F ε q) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪ξ, product (fun u => Pinch.matrix M D i j (e u)) f⟫_ℂ) := by
  refine mixed_bra_boundary M D i j e f ξ (d := fun ε u => ε * c u) ?_ hF
  refine tendsto_pi_nhds.mpr fun u => ?_
  simpa only [id_eq, Pi.zero_apply, zero_mul] using
    ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (c u)).mono_left nhdsWithin_le_nhds

end StressTensor.IsingIII.RealTime.Word
end
