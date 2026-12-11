import Target

open scoped BigOperators ComplexConjugate
open Matrix

private theorem sumOffDiagonal {ι R : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup R] (f : ι → ι → R) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))

private theorem absOffDiagonal {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) :
    |Complex.normSq (∑ i, y i) - ∑ i, Complex.normSq (y i)| ≤
    (∑ i, ‖y i‖) ^ 2 - ∑ i, ‖y i‖ ^ 2 := by
  have hsum :
      (∑ i, ∑ j, (y i * conj (y j)).re) = Complex.normSq (∑ i, y i) := by
    simp only [← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,
      Complex.mul_conj, Complex.ofReal_re]
  have hdiag (i : ι) : (y i * conj (y i)).re = Complex.normSq (y i) := by
    simp [Complex.mul_conj]
  have hleft :
      (∑ i, ∑ j ∈ Finset.univ.erase i, (y i * conj (y j)).re) =
      Complex.normSq (∑ i, y i) - ∑ i, Complex.normSq (y i) := by
    rw [sumOffDiagonal, hsum]
    simp only [hdiag]
  have hright :
      (∑ i, ∑ j ∈ Finset.univ.erase i, ‖y i‖ * ‖y j‖) =
      (∑ i, ‖y i‖) ^ 2 - ∑ i, ‖y i‖ ^ 2 := by
    rw [sumOffDiagonal, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, pow_two]
  rw [← hleft, ← hright]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (y i * conj (y j))

private theorem disturbanceUpper {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (x : ι → ℂ) {t : ℝ} (ht : 0 < t)
    (h : (∑ i, b i ^ 2 / (t + b i ^ 2)) ≤ 1) :
    |Complex.normSq (∑ i, (b i : ℂ) * x i) - ∑ i, Complex.normSq (x i) * b i ^ 2| ≤
      t * ∑ i, Complex.normSq (x i) := by
  let y (i : ι) := (b i : ℂ) * x i
  let w (i : ι) := t + b i ^ 2
  have hw (i : ι) : 0 < w i := by dsimp [w]; positivity
  have hweight (i : ι) : ‖y i‖ ^ 2 = (b i ^ 2 / w i) * (w i * ‖x i‖ ^ 2) := by
    rw [show ‖y i‖ = |b i| * ‖x i‖ by simp [y, Real.norm_eq_abs],
      mul_pow, sq_abs]
    field_simp [ne_of_gt (hw i)]
  have hbound := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => ‖y i‖) (f := fun i => b i ^ 2 / w i)
    (g := fun i => w i * ‖x i‖ ^ 2)
    (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)
    (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    (fun i _ => (hweight i).le)
  have hsumNonneg : 0 ≤ ∑ i, w i * ‖x i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have hsum : (∑ i, ‖y i‖) ^ 2 ≤ ∑ i, w i * ‖x i‖ ^ 2 := by
    apply hbound.trans
    exact mul_le_of_le_one_left hsumNonneg h
  have hterm (i : ι) : Complex.normSq (y i) = Complex.normSq (x i) * b i ^ 2 := by
    simp [y, Complex.normSq_mul, Complex.normSq_ofReal, pow_two, mul_comm]
  have hbalance :
      (∑ i, w i * ‖x i‖ ^ 2) - ∑ i, ‖y i‖ ^ 2 = t * ∑ i, Complex.normSq (x i) := by
    simp only [← Complex.normSq_eq_norm_sq, hterm, w, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ i, b i ^ 2 * Complex.normSq (x i)) =
      ∑ i, Complex.normSq (x i) * b i ^ 2 by simp only [mul_comm]]
    ring
  calc
    _ = |Complex.normSq (∑ i, y i) - ∑ i, Complex.normSq (y i)| := by
      conv_rhs => simp only [hterm]
    _ ≤ (∑ i, ‖y i‖) ^ 2 - ∑ i, ‖y i‖ ^ 2 := absOffDiagonal y
    _ ≤ _ := hbalance ▸ sub_le_sub_right hsum _

private def complexMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofReal

private theorem complexMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    complexMatrix (A * B) = complexMatrix A * complexMatrix B := by
  exact Matrix.map_mul (f := Complex.ofRealHom)

private theorem complexMatrix_one {d : ℕ} :
    complexMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexMatrix, Matrix.one_apply, h]

private theorem complexMatrix_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    complexMatrix Aᵀ = (complexMatrix A)ᵀ := rfl

private theorem complexMatrix_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (complexMatrix A)ᴴ = (complexMatrix A)ᵀ := by
  ext i j
  simp [complexMatrix, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private def realBasis {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ * A = 1) : ZhouWuChauBasis d where
  vec j i := A i j
  orthonormal i j := by
    have h : (Aᵀ * A) i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := congrFun₂ hA i j
    have hc := congrArg Complex.ofReal h
    by_cases hij : i = j
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij,
        zhouWuChauInner, Complex.ofReal_sum, Complex.ofReal_mul] using hc
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij,
        zhouWuChauInner, Complex.ofReal_sum, Complex.ofReal_mul] using hc

private theorem overlapReal {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (i j : Fin d) :
    zhouWuChauOverlapSq ((realBasis A hA).vec i) ((realBasis B hB).vec j) =
      ((Aᵀ * B) i j) ^ 2 := by
  simp only [realBasis, zhouWuChauOverlapSq, zhouWuChauInner, Matrix.mul_apply,
    Matrix.transpose_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.normSq_ofReal, pow_two]

private theorem basisCoords {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ * A = 1) (x : Fin d → ℂ) (i : Fin d) :
    zhouWuChauInner ((realBasis A hA).vec i) x = ((complexMatrix A)ᵀ *ᵥ x) i := by
  simp [realBasis, zhouWuChauInner, Matrix.mulVec, dotProduct, complexMatrix]

private theorem coordNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A * Aᵀ = 1) (x : Fin d → ℂ) :
    (∑ i, Complex.normSq (((complexMatrix A)ᵀ *ᵥ x) i)) = ∑ i, Complex.normSq (x i) := by
  let U := complexMatrix A
  let y := Uᵀ *ᵥ x
  have hU : U * Uᵀ = 1 := by
    simpa only [complexMatrix_mul, complexMatrix_transpose, complexMatrix_one] using
      congrArg complexMatrix hA
  have hstar : star y = star x ᵥ* U := by
    dsimp only [y]
    rw [Matrix.star_mulVec, ← complexMatrix_transpose,
      complexMatrix_conjTranspose, complexMatrix_transpose, Matrix.transpose_transpose]
  have normSum (z : Fin d → ℂ) :
      (star z ⬝ᵥ z).re = ∑ i, Complex.normSq (z i) := by
    simp [dotProduct, Complex.re_sum, mul_comm, Complex.mul_conj]
  change (∑ i, Complex.normSq (y i)) = _
  rw [← normSum y, ← normSum x, hstar, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private theorem expandInBasis {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : A * Aᵀ = 1) (hB : Bᵀ * B = 1) (x : Fin d → ℂ) (j : Fin d) :
    zhouWuChauInner ((realBasis B hB).vec j) x =
      ∑ i, (((Aᵀ * B) i j : ℝ) : ℂ) * (((complexMatrix A)ᵀ *ᵥ x) i) := by
  let U := complexMatrix A
  let V := complexMatrix B
  have hU : U * Uᵀ = 1 := by
    simpa only [complexMatrix_mul, complexMatrix_transpose, complexMatrix_one] using
      congrArg complexMatrix hA
  rw [basisCoords]
  have hmul : (Uᵀ * V)ᵀ *ᵥ (Uᵀ *ᵥ x) = Vᵀ *ᵥ x := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  have h := congrFun hmul j
  rw [← complexMatrix_transpose, ← complexMatrix_mul] at h
  simpa only [complexMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.map_apply, U, V] using h.symm

private noncomputable def outcomeDifference {d : ℕ} (A B : ZhouWuChauBasis d) (x : Fin d → ℂ)
    (j : Fin d) : ℝ :=
  |zhouWuChauOverlapSq (B.vec j) x -
    ∑ i, zhouWuChauOverlapSq (A.vec i) x * zhouWuChauOverlapSq (B.vec j) (A.vec i)|

private theorem outcomeInBasis {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ * A = 1) (hAr : A * Aᵀ = 1) (hB : Bᵀ * B = 1)
    (x : Fin d → ℂ) (j : Fin d) :
    outcomeDifference (realBasis A hA) (realBasis B hB) x j =
      |Complex.normSq (∑ i, (((Aᵀ * B) i j : ℝ) : ℂ) * (((complexMatrix A)ᵀ *ᵥ x) i)) -
        ∑ i, Complex.normSq (((complexMatrix A)ᵀ *ᵥ x) i) * ((Aᵀ * B) i j) ^ 2| := by
  have bOverlap (i : Fin d) :
      zhouWuChauOverlapSq ((realBasis B hB).vec j) ((realBasis A hA).vec i) =
        ((Aᵀ * B) i j) ^ 2 := by
    rw [overlapReal]
    have h : (Aᵀ * B)ᵀ = Bᵀ * A := by simp only [Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [← h, Matrix.transpose_apply]
  unfold outcomeDifference
  simp_rw [bOverlap]
  simp only [zhouWuChauOverlapSq, basisCoords A hA]
  rw [expandInBasis A B hAr hB]

private theorem outcomeBound {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ * A = 1) (hAr : A * Aᵀ = 1) (hB : Bᵀ * B = 1)
    {t : ℝ} (ht : 0 < t) (x : Fin d → ℂ) (hx : (∑ i, Complex.normSq (x i)) = 1) (j : Fin d)
    (hb : (∑ i, ((Aᵀ * B) i j) ^ 2 / (t + ((Aᵀ * B) i j) ^ 2)) ≤ 1) :
    outcomeDifference (realBasis A hA) (realBasis B hB) x j ≤ t := by
  rw [outcomeInBasis A B hA hAr hB]
  have h := disturbanceUpper (fun i => (Aᵀ * B) i j)
    ((complexMatrix A)ᵀ *ᵥ x) ht hb
  rwa [coordNorm A hAr, hx, mul_one] at h

private theorem boundDisturbance {d : ℕ} [Nonempty (Fin d)]
    (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ * A = 1) (hAr : A * Aᵀ = 1) (hB : Bᵀ * B = 1)
    {t : ℝ} (ht : 0 < t)
    (hb : ∀ j : Fin d, (∑ i, ((Aᵀ * B) i j) ^ 2 / (t + ((Aᵀ * B) i j) ^ 2)) ≤ 1) :
    zhouWuChauDisturbance (realBasis A hA) (realBasis B hB) ≤ t := by
  let ψ : {v : Fin d → ℂ // (∑ k : Fin d, Complex.normSq (v k)) = 1} :=
    ⟨fun i => if i = Classical.choice (inferInstance : Nonempty (Fin d)) then 1 else 0, by simp⟩
  let _ := Nonempty.intro ψ
  exact ciSup_le fun x => ciSup_le fun j => outcomeBound A B hA hAr hB ht x.1 x.2 j (hb j)

private def standardBasis (d : ℕ) : ZhouWuChauBasis d :=
  realBasis 1 (by simp)

private theorem standardOutcome {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : Bᵀ * B = 1)
    (x : Fin d → ℂ) (j : Fin d) :
    outcomeDifference (standardBasis d) (realBasis B hB) x j =
      |Complex.normSq (∑ i, (B i j : ℂ) * x i) -
        ∑ i, Complex.normSq (x i) * (B i j) ^ 2| := by
  simpa only [standardBasis, complexMatrix_one, Matrix.transpose_one,
    Matrix.one_mulVec, Matrix.one_mul] using
    outcomeInBasis 1 B (by simp) (by simp) hB x j

-- Rational orthogonal matrices obtained from skew matrices by the Cayley transform.
private noncomputable def intermediateMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 1000072825027208111789510795201 : ℝ) • !![1000022806203611568670489204799, -5114369934837562766278800000, 1130715595343206957875000000, 5481578600830299569050600000, 4126981152221336486437600000, 5052470245232266002530600000;
    5165689184146581126278800000, 1000022776194967869610489204799, 4792432892276387847657200000, -3480184509729281329425800000, -5385618859576780168351800000, -3055178671280073334570800000;
    -1229319624667890917875000000, -4727651565979291087657200000, 1000022735206194973070489204799, 5674489776642906682807600000, 4320831242733402108182600000, 5045106113746130492680600000;
    -5438596486941264649050600000, 3519696717640250049425800000, -5645663405805113482807600000, 1000031752630505043470489204799, -1519946149944923761872400000, -2449232602033482812443000000;
    -4072985200119669726437600000, 5414422688122733768351800000, -4279095263373670668182600000, 1440334463935533721872400000, 1000022795206821869450489204799, -5811542265916937030126400000;
    -5067476579105681602530600000, 3144955010888458814570800000, -5074872044895873812680600000, 2390669966581519012443000000, 5748716533043333790126400000, 1000022783703482451870489204799]

private noncomputable def finalMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 1129925156455526117022128225849 : ℝ) • !![1008941047347648072237871774151, -1189890644378314770610000000, -63606666377070500028542400000, -477873834565682237033323400000, 161973862166247674521285000000, -11075402167279519933464600000;
    11343996367115146850610000000, 1089054884448985948877871774151, -159683685777378613731813800000, -40821779481784196873310400000, -248555389397082414849095800000, -40206377770580621339501400000;
    -3760009570771784371457600000, 201087941054784382531813800000, 1070564423616244035317871774151, -97627078792416563030540800000, 172689911367466628114292800000, 225431418322725013496119200000;
    492742536150649064673323400000, 35024482809910907473310400000, 84121074371950264630540800000, 1009837698664167184297871774151, -52896979621437628502882400000, 55338184040194417059218200000;
    -113279699348759598281285000000, 209512643892998460369095800000, -114691786548883247834292800000, 131663976683883095822882400000, 1025111655682707046857871774151, -372370119210625959758652000000;
    -54758570341159032026535400000, 71625970320246898699501400000, -284336817018032402016119200000, 7900179452428450900781800000, 324409838028910754558652000000, 1040408812526907568477871774151]

private def testVector : Fin 6 → ℝ := ![28, -40, 30, -9, 65, 49]

private theorem intermediate_columns : intermediateMatrixᵀ * intermediateMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [intermediateMatrix, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ]

private theorem intermediate_rows : intermediateMatrix * intermediateMatrixᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [intermediateMatrix, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ]

private theorem final_columns : finalMatrixᵀ * finalMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finalMatrix, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ]

private theorem relative_mass (j : Fin 6) :
    (∑ i, ((intermediateMatrixᵀ * finalMatrix) i j) ^ 2 /
      ((21843 / 50000 : ℝ) + ((intermediateMatrixᵀ * finalMatrix) i j) ^ 2)) ≤ 1 := by
  fin_cases j <;>
    norm_num [intermediateMatrix, finalMatrix, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_succ]

private theorem errorIntermediate :
    zhouWuChauError (standardBasis 6) (realBasis intermediateMatrix intermediate_columns) ≤
      501 / 50000 := by
  unfold zhouWuChauError
  refine ciInf_le_of_le (Finite.bddBelow_range _) (Equiv.refl (Fin 6)) ?_
  apply ciSup_le
  intro i
  change √(1 - zhouWuChauOverlapSq ((standardBasis 6).vec i)
    ((realBasis intermediateMatrix intermediate_columns).vec i)) ≤ _
  rw [standardBasis, overlapReal, Matrix.transpose_one, Matrix.one_mul, Real.sqrt_le_iff]
  constructor
  · norm_num
  · fin_cases i <;> norm_num [intermediateMatrix, Matrix.smul_apply]

private theorem errorFinal :
    (4469 / 10000 : ℝ) ≤
      zhouWuChauError (standardBasis 6) (realBasis finalMatrix final_columns) := by
  unfold zhouWuChauError
  apply le_ciInf
  intro σ
  apply le_ciSup_of_le (Finite.bddAbove_range _) (0 : Fin 6)
  rw [standardBasis, overlapReal, Matrix.transpose_one, Matrix.one_mul]
  apply Real.le_sqrt_of_sq_le
  generalize h : σ 0 = j
  fin_cases j <;> norm_num [finalMatrix, Matrix.smul_apply]

private noncomputable def testMass : ℝ := ∑ i, testVector i ^ 2

private theorem testMass_pos : 0 < testMass := by
  norm_num [testMass, testVector, Fin.sum_univ_succ]

private noncomputable def unitTest : {x : Fin 6 → ℂ // ∑ i, Complex.normSq (x i) = 1} :=
  ⟨fun i => ((testVector i / √testMass : ℝ) : ℂ), by
    simp_rw [Complex.normSq_ofReal, ← pow_two, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt testMass_pos.le]
    exact div_self (ne_of_gt testMass_pos)⟩

private theorem testOutcome :
    (4469 / 10000 : ℝ) ≤
      outcomeDifference (standardBasis 6) (realBasis finalMatrix final_columns) unitTest.1 4 := by
  rw [standardOutcome]
  simp only [unitTest]
  have hs : Complex.normSq (∑ i, (finalMatrix i 4 : ℂ) *
      ((testVector i / √testMass : ℝ) : ℂ)) =
      (∑ i, finalMatrix i 4 * testVector i) ^ 2 / testMass := by
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.normSq_ofReal,
      ← pow_two, ← mul_div_assoc]
    rw [← Finset.sum_div, div_pow, Real.sq_sqrt testMass_pos.le]
  rw [hs]
  simp_rw [Complex.normSq_ofReal, ← pow_two, div_pow, Real.sq_sqrt testMass_pos.le]
  apply le_trans ?_ (le_abs_self _)
  norm_num [testMass, testVector, finalMatrix, Matrix.smul_apply, Fin.sum_univ_succ]

private theorem disturbanceFinal :
    (4469 / 10000 : ℝ) ≤
      zhouWuChauDisturbance (standardBasis 6) (realBasis finalMatrix final_columns) := by
  let A := standardBasis 6
  let B := realBasis finalMatrix final_columns
  change (4469 / 10000 : ℝ) ≤
    ⨆ (x : {ψ : Fin 6 → ℂ // ∑ i, Complex.normSq (ψ i) = 1}),
      ⨆ j, outcomeDifference A B x.1 j
  refine le_ciSup_of_le ?_ unitTest ?_
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    apply ciSup_le
    intro j
    have hmass : (∑ i, (finalMatrix i j) ^ 2 / (1 + (finalMatrix i j) ^ 2)) ≤ 1 := by
      have hcol : (∑ i, finalMatrix i j ^ 2) = 1 := by
        have h := congrFun₂ final_columns j j
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
      rw [← hcol]
      exact Finset.sum_le_sum fun i _ => div_le_self (sq_nonneg _)
        (by linarith [sq_nonneg (finalMatrix i j)])
    have h := disturbanceUpper (fun i => finalMatrix i j) x.1 (by norm_num) hmass
    rw [x.2, mul_one] at h
    simpa only [A, B, standardOutcome] using h
  · exact le_ciSup_of_le (Finite.bddAbove_range _) (4 : Fin 6) testOutcome

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have hclaim := claim 6 (by decide) (standardBasis 6)
    (realBasis intermediateMatrix intermediate_columns) (realBasis finalMatrix final_columns)
  have hdist := boundDisturbance intermediateMatrix finalMatrix intermediate_columns
    intermediate_rows final_columns (by norm_num) relative_mass
  have h := (le_min errorFinal disturbanceFinal).trans hclaim
  linarith [errorIntermediate, hdist]
