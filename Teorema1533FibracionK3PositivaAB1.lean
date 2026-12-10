import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Teorema #1533 del Índice Maestro de MILO — Extracto puro (fibracion_eliptica_K3_positiva_y_seccion_racional_8_150)

Fuente exacta en el proyecto MILO:
FORMAL_N3/FamiliaInfinita7de9_ConSigno_y_K3_8_150.lean, líneas 21-96, 202-217 y 903-951 (Sección 8.150).

Certifica algebraicamente en el dominio ESTRICTAMENTE POSITIVO (+z² > 0):
(1) la identidad entera universal de la sección genérica q(2P₀) = -2/u sobre la superficie K3
    positiva 1 - F(p)F(q) = □;
(2) la ecuación exacta de Weierstrass en la fibra de AB1 u₀ = 336/625 (E_u : w² = (t-1)(t²-u²))
    para el punto generador Q_AB1 = (3136/625, 31248/3125) y la recuperación q = 7/18;
(3) la referencia reproducible exacta AB1 (estrictamente positivo 7/9 en geometría T6, gcd = 1,
    c10 = 360721 y c22 = 222121 estrictamente no cuadrados).
-/

namespace MILO_Seccion_8_150

private lemma coprime_of_bezout {a b : ℕ} (u v : ℤ) (h : u * (a : ℤ) + v * (b : ℤ) = 1) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a b
  have hga : (g : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
  have hgb : (g : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
  have hg1 : (g : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hga u) (dvd_mul_of_dvd_right hgb v)
  have hg1_nat : g ∣ 1 := by exact_mod_cast hg1
  exact Nat.dvd_one.mp hg1_nat

/-- Matriz 3×3 de enteros. -/
structure Matriz3x3 where
  c00 : ℤ
  c01 : ℤ
  c02 : ℤ
  c10 : ℤ
  c11 : ℤ
  c12 : ℤ
  c20 : ℤ
  c21 : ℤ
  c22 : ℤ

/-- Las ocho sumas (3 filas, 3 columnas y 2 diagonales) coinciden con `3 * c11`. -/
def EsMagica (M : Matriz3x3) : Prop :=
  M.c00 + M.c01 + M.c02 = 3 * M.c11 ∧
  M.c10 + M.c11 + M.c12 = 3 * M.c11 ∧
  M.c20 + M.c21 + M.c22 = 3 * M.c11 ∧
  M.c00 + M.c10 + M.c20 = 3 * M.c11 ∧
  M.c01 + M.c11 + M.c21 = 3 * M.c11 ∧
  M.c02 + M.c12 + M.c22 = 3 * M.c11 ∧
  M.c00 + M.c11 + M.c22 = 3 * M.c11 ∧
  M.c02 + M.c11 + M.c20 = 3 * M.c11

/-- Las nueve entradas son estrictamente no nulas. -/
def NueveNoNulas (M : Matriz3x3) : Prop :=
  M.c00 ≠ 0 ∧ M.c01 ≠ 0 ∧ M.c02 ≠ 0 ∧
  M.c10 ≠ 0 ∧ M.c11 ≠ 0 ∧ M.c12 ≠ 0 ∧
  M.c20 ≠ 0 ∧ M.c21 ≠ 0 ∧ M.c22 ≠ 0

/-- Las nueve entradas son distintas dos a dos (los 36 pares). -/
def NueveDistintas (M : Matriz3x3) : Prop :=
  M.c00 ≠ M.c01 ∧ M.c00 ≠ M.c02 ∧ M.c00 ≠ M.c10 ∧ M.c00 ≠ M.c11 ∧
  M.c00 ≠ M.c12 ∧ M.c00 ≠ M.c20 ∧ M.c00 ≠ M.c21 ∧ M.c00 ≠ M.c22 ∧
  M.c01 ≠ M.c02 ∧ M.c01 ≠ M.c10 ∧ M.c01 ≠ M.c11 ∧ M.c01 ≠ M.c12 ∧
  M.c01 ≠ M.c20 ∧ M.c01 ≠ M.c21 ∧ M.c01 ≠ M.c22 ∧
  M.c02 ≠ M.c10 ∧ M.c02 ≠ M.c11 ∧ M.c02 ≠ M.c12 ∧ M.c02 ≠ M.c20 ∧
  M.c02 ≠ M.c21 ∧ M.c02 ≠ M.c22 ∧
  M.c10 ≠ M.c11 ∧ M.c10 ≠ M.c12 ∧ M.c10 ≠ M.c20 ∧ M.c10 ≠ M.c21 ∧ M.c10 ≠ M.c22 ∧
  M.c11 ≠ M.c12 ∧ M.c11 ≠ M.c20 ∧ M.c11 ≠ M.c21 ∧ M.c11 ≠ M.c22 ∧
  M.c12 ≠ M.c20 ∧ M.c12 ≠ M.c21 ∧ M.c12 ≠ M.c22 ∧
  M.c20 ≠ M.c21 ∧ M.c20 ≠ M.c22 ∧
  M.c21 ≠ M.c22

/-- Primitividad global: todo divisor natural común de las 9 entradas es 1. -/
def EsPrimitiva (M : Matriz3x3) : Prop :=
  ∀ d : ℕ,
    d ∣ M.c00.natAbs → d ∣ M.c01.natAbs → d ∣ M.c02.natAbs →
    d ∣ M.c10.natAbs → d ∣ M.c11.natAbs → d ∣ M.c12.natAbs →
    d ∣ M.c20.natAbs → d ∣ M.c21.natAbs → d ∣ M.c22.natAbs →
    d = 1

/-- Cuadrado positivo no nulo `+r²`. -/
def EsCuadradoPos (x : ℤ) : Prop := ∃ r : ℤ, r ≠ 0 ∧ x = r ^ 2

/-- Cuadrado negativo no nulo `-r²`. -/
def EsCuadradoNeg (x : ℤ) : Prop := ∃ r : ℤ, r ≠ 0 ∧ x = -(r ^ 2)

/-- Cuadrado con signo `±r²`. -/
def EsCuadradoConSigno (x : ℤ) : Prop := ∃ r : ℤ, x = r ^ 2 ∨ x = -(r ^ 2)

private lemma no_cuadrado_con_signo_entre {x r : ℤ}
    (hr : 0 ≤ r) (h1 : r ^ 2 < |x|) (h2 : |x| < (r + 1) ^ 2) :
    ¬ EsCuadradoConSigno x := by
  rintro ⟨k, hk | hk⟩
  · have habs : |x| = k ^ 2 := by rw [hk, abs_of_nonneg (sq_nonneg k)]
    rw [habs] at h1 h2
    have hlt1 : r < |k| := by nlinarith [sq_abs k, abs_nonneg k]
    have hlt2 : |k| < r + 1 := by nlinarith [sq_abs k, abs_nonneg k]
    omega
  · have habs : |x| = k ^ 2 := by
      rw [hk, abs_neg, abs_of_nonneg (sq_nonneg k)]
    rw [habs] at h1 h2
    have hlt1 : r < |k| := by nlinarith [sq_abs k, abs_nonneg k]
    have hlt2 : |k| < r + 1 := by nlinarith [sq_abs k, abs_nonneg k]
    omega


/-! ### Parte 5: Superficie K3 positiva `1 - F(p)F(q) = □`, sección `2P₀` y contraste exacto con AB1 -/

/-- Matriz de referencia histórica `AB1` (Bremner–Sallows, positivo 7/9, centro `425²`, geometría `T6`). -/
def matrizAB1 : Matriz3x3 where
  c00 := 373 ^ 2
  c01 := 289 ^ 2
  c02 := 565 ^ 2
  c10 := 360721
  c11 := 425 ^ 2
  c12 := 23 ^ 2
  c20 := 205 ^ 2
  c21 := 527 ^ 2
  c22 := 222121

/-- **Teorema 5 (Sección 8.150 — #1533) — Fibración elíptica K3 positiva `E_u`, sección genérica `2P₀` y contraste con AB1:**
Certifica algebraicamente:
(1) la identidad entera universal de la sección genérica `q(2P₀) = -2/u` sobre la superficie K3
    positiva `1 - F(p)F(q) = □`: para todo `(U, D_u) ∈ ℤ²`,
    `(U² + 4 D_u²)² + 8 U²(U² - 4 D_u²) = (3 U² - 4 D_u²)²`;
(2) la ecuación exacta de Weierstrass en la fibra de AB1 `u₀ = 336/625` (`E_u: w² = (t-1)(t²-u²)`)
    para el punto generador `Q_AB1 = (3136/625, 31248/3125)` y la identidad de recuperación `q = 7/18`;
(3) la referencia reproducible exacta `AB1` (positivo 7/9 en geometría `T6`, `gcd = 1`, `c10 = 360721`
    y `c22 = 222121` estrictamente no cuadrados). -/
theorem fibracion_eliptica_K3_positiva_y_seccion_racional_8_150 (U Du : ℤ) :
    ((U ^ 2 + 4 * Du ^ 2) ^ 2 + 8 * U ^ 2 * (U ^ 2 - 4 * Du ^ 2) = (3 * U ^ 2 - 4 * Du ^ 2) ^ 2) ∧
    -- Ecuación despejada de E_{336/625} en Q_AB1 = (3136/625, 31248/3125):
    ((31248 : ℤ) ^ 2 * 625 = (3136 - 625) * (3136 ^ 2 - 336 ^ 2) * 25) ∧
    -- Recuperación exacta de q = 7/18 desde Q_AB1:
    ((-336 * (3136 - 625) * 5 + 31248 * 625) * 18 = 7 * (3136 * (3136 - 625) * 5)) ∧
    -- Referencia reproducible AB1 (positivo, primitivo, exactamente 7/9, T6):
    (EsMagica matrizAB1 ∧ NueveNoNulas matrizAB1 ∧ NueveDistintas matrizAB1 ∧ EsPrimitiva matrizAB1 ∧
      ¬ EsCuadradoConSigno matrizAB1.c10 ∧ ¬ EsCuadradoConSigno matrizAB1.c22) := by
  refine ⟨by ring, by norm_num, by norm_num, ?_⟩
  have hMag : EsMagica matrizAB1 := by dsimp [EsMagica, matrizAB1]; norm_num
  have hNN : NueveNoNulas matrizAB1 := by dsimp [NueveNoNulas, matrizAB1]; norm_num
  have hDist : NueveDistintas matrizAB1 := by dsimp [NueveDistintas, matrizAB1]; norm_num
  have hPrim : EsPrimitiva matrizAB1 := by
    intro g _ _ _ _ hg11 hg12 _ _ _
    have hcop : Nat.Coprime 180625 529 := coprime_of_bezout (-65) 22194 (by norm_num)
    have h11 : matrizAB1.c11.natAbs = 180625 := by rfl
    have h12 : matrizAB1.c12.natAbs = 529 := by rfl
    rw [h11] at hg11; rw [h12] at hg12
    have : g ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hg11 hg12
    exact Nat.dvd_one.mp this
  have hns10 : ¬ EsCuadradoConSigno matrizAB1.c10 :=
    no_cuadrado_con_signo_entre (r := 600) (by norm_num) (by dsimp [matrizAB1]; norm_num) (by dsimp [matrizAB1]; norm_num)
  have hns22 : ¬ EsCuadradoConSigno matrizAB1.c22 :=
    no_cuadrado_con_signo_entre (r := 471) (by norm_num) (by dsimp [matrizAB1]; norm_num) (by dsimp [matrizAB1]; norm_num)
  exact ⟨hMag, hNN, hDist, hPrim, hns10, hns22⟩


#print axioms fibracion_eliptica_K3_positiva_y_seccion_racional_8_150

end MILO_Seccion_8_150
