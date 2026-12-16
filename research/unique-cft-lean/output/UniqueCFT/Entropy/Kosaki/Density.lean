module

public import UniqueCFT.Entropy.Kosaki.Fiber

/-! Conditional square-root change of measure with a spectator record.
Here p is the conditional auxiliary law, g the square root of the
unperturbed local mass and c a conditional unit vector on the spectators.
The vector error is exactly the scalar density error in that measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Fiber

open Matrix WithLp
open scoped RealInnerProductSpace

variable {B C R U ι : Type*} [Fintype U] [Fintype C] [Fintype B] [Fintype R]
    [DecidableEq B]

/-- Multiply a function of the visible coordinates by the two reference
amplitudes, including the independent spectator. -/
def embed (g : B → U → ℝ) (c : B → C → ℝ) :
    (B → U → ℝ) →ₗ[ℝ] FiberSpace (B × C) U where
  toFun f := toLp 2 fun w => c w.1 w.2 • toLp 2 (fun u => g w.1 u * f w.1 u)
  map_add' f f' := by
    apply PiLp.ext
    intro w
    apply PiLp.ext
    intro u
    simp [mul_add]
  map_smul' a f := by
    apply PiLp.ext
    intro w
    apply PiLp.ext
    intro u
    simp [mul_left_comm]

/-- The boundary block of the vector with a given auxiliary record. -/
def recordVector (g : B → U → ℝ) (c : B → C → ℝ)
    (D : B × R → U → ℝ) (ω : B × R) : FiberSpace (B × C) U :=
  project U Prod.fst ω.1 (embed g c (fun b => D (b, ω.2)))

/-- An approximation separated between the auxiliary and observed records. -/
def separated [Fintype ι] (h : ι → R → ℝ) (f : ι → B → U → ℝ)
    (ω : B × R) (u : U) := ∑ i, h i ω.2 * f i ω.1 u

omit [Fintype R] in
theorem recordVector_separated [Fintype ι] (g : B → U → ℝ) (c : B → C → ℝ)
    (h : ι → R → ℝ) (f : ι → B → U → ℝ) :
    recordVector g c (separated h f) =
      gramVector (project U Prod.fst) h (fun i => embed g c (f i)) := by
  funext ω
  have he : (fun b => separated h f (b, ω.2)) = ∑ i, h i ω.2 • f i := by
    funext b u
    simp [separated, Finset.sum_apply]
  rw [recordVector, he, map_sum, gramVector]
  simp only [map_smul]

omit [Fintype B] [Fintype R] [Fintype C] in
theorem recordVector_sub (g : B → U → ℝ) (c : B → C → ℝ)
    (D E : B × R → U → ℝ) :
    recordVector g c D - recordVector g c E = recordVector g c (D - E) := by
  funext ω
  have he : (fun b => (D - E) (b, ω.2)) = (fun b => D (b, ω.2)) - fun b => E (b, ω.2) := rfl
  rw [Pi.sub_apply, recordVector, recordVector, recordVector, he, map_sub, map_sub]

omit [Fintype B] [Fintype R] [Fintype C] in
theorem recordVector_apply (g : B → U → ℝ) (c : B → C → ℝ) (D : B × R → U → ℝ)
    (ω : B × R) (w : B × C) :
    recordVector g c D ω w =
      if w.1 = ω.1 then c w.1 w.2 • toLp 2 (fun u => g w.1 u * D ω u) else 0 := by
  rw [recordVector, project_apply]
  by_cases hw : w.1 = ω.1
  · simp [embed, hw]
  · simp [hw]

variable {c : B → C → ℝ} {p : B × R → ℝ}

omit [Fintype R] in
theorem recordVector_norm_sq (g : B → U → ℝ) (hc : ∀ b, ∑ j, c b j ^ 2 = 1)
    (D : B × R → U → ℝ) (ω : B × R) :
    ‖recordVector g c D ω‖ ^ 2 = ∑ u, (g ω.1 u) ^ 2 * (D ω u) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ω.1]
  · simp only [recordVector_apply, ↓reduceIte, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← Finset.sum_mul, hc, one_mul, EuclideanSpace.real_norm_sq_eq]
  · intro b _ hb
    simp [recordVector_apply, hb]
  · simp

/-- L² error identity, including the auxiliary conditional probabilities. -/
theorem energy_error [Fintype ι] (g : B → U → ℝ) (hc : ∀ b, ∑ j, c b j ^ 2 = 1)
    (D : B × R → U → ℝ) (h : ι → R → ℝ) (f : ι → B → U → ℝ) (p : B × R → ℝ) :
    energy p (recordVector g c D - gramVector (project U Prod.fst) h
        (fun i => embed g c (f i))) =
      ∑ ω, p ω * ∑ u, g ω.1 u ^ 2 * (D ω u - separated h f ω u) ^ 2 := by
  rw [← recordVector_separated, recordVector_sub]
  simp only [energy, recordVector_norm_sq g hc, Pi.sub_apply]

/-- The true square-root table before integrating the auxiliary record. -/
def amplitude (p : B × R → ℝ) (g : B → U → ℝ)
    (D : B × R → U → ℝ) (ω : B × R) (u : U) :=
  Real.sqrt (p ω) * (g ω.1 u * D ω u)

theorem energy_eq_trace (hp : ∀ ω, 0 ≤ p ω) (g : B → U → ℝ)
    (hc : ∀ b, ∑ j, c b j ^ 2 = 1) (D : B × R → U → ℝ) :
    energy p (recordVector g c D) = (density (amplitude p g D)).trace := by
  rw [trace_density, norm_vector_sq]
  simp only [energy, recordVector_norm_sq g hc, amplitude, mul_pow, Real.sq_sqrt (hp _),
    Finset.mul_sum]

variable [DecidableEq U]

omit [Fintype R] in
theorem recordVector_pair (g : B → U → ℝ) (hc : ∀ b, ∑ j, c b j ^ 2 = 1)
    (D : B × R → U → ℝ) (X : Matrix U U ℝ) (ω : B × R) :
    ⟪recordVector g c D ω, act (B × C) X (recordVector g c D ω)⟫ =
      let v : EuclideanSpace ℝ U := toLp 2 (fun u => g ω.1 u * D ω u)
      ⟪v, toEuclideanCLM (𝕜 := ℝ) (n := U) X v⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ω.1]
  · simp only [act_apply, recordVector_apply, ↓reduceIte, map_smul,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, ← Finset.sum_mul,
      hc, one_mul]
  · intro b _ hb
    simp [act_apply, recordVector_apply, hb]
  · simp

/-- Exact identification of the finite physical test with the joint
two-sided pairing. -/
theorem joint_trace (hp : ∀ ω, 0 ≤ p ω) (g : B → U → ℝ)
    (hc : ∀ b, ∑ j, c b j ^ 2 = 1) (D : B × R → U → ℝ) (X : Matrix U U ℝ) :
    (density (amplitude p g D) * X).trace =
      weightedPair p (act (B × C) X) (recordVector g c D) (recordVector g c D) := by
  rw [trace_density_mul, PiLp.inner_apply, weightedPair]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [act_apply, recordVector_pair g hc]
  let v : EuclideanSpace ℝ U := toLp 2 (fun u => g ω.1 u * D ω u)
  have he : vector (amplitude p g D) ω = Real.sqrt (p ω) • v := rfl
  rw [he, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (hp ω)]

end UniqueCFT.Entropy.Kosaki.Fiber
end
