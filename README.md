# Logro Matemático #15 — Teorema #1533 de MILO (`fibracion_eliptica_K3_positiva_y_seccion_racional_8_150`)

**Fibración elíptica $E_u$ de la superficie K3 positiva $1 - F(p)F(q) = \square$, sección genérica $2P_0$ y ubicación exacta de AB1**  
*Elliptic fibration $E_u$ of the positive K3 surface $1 - F(p)F(q) = \square$, generic section $2P_0$, and exact location of AB1*

- **Autor / Author:** Guillermo Antonio Rojas Avilés — MILO (Honda, Tolima, Colombia) · <https://cuadradosmagicos3x3.com/>
- **Fecha / Date:** 9 de diciembre de 2026
- **Índice Maestro MILO:** Teorema `#1533` (`FORMAL_N3/FamiliaInfinita7de9_ConSigno_y_K3_8_150.lean`, Sección 8.150, líneas 21–96, 202–217 y 903–951)
- **Verificación formal / Formal verification:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, axiomas estándar únicamente)

---

## Resumen científico (Español)

Este paquete certifica de forma autocontenida y verificada a máquina el **Teorema `#1533`** del proyecto MILO, situado íntegramente en el dominio **estrictamente positivo** ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$):
1. **Sección genérica $2P_0$ de rango $\ge 1$** sobre la superficie K3 positiva $1 - F(p)F(q) = \square$ (con $F(x) = 4x(1-x^2)/(1+x^2)^2$): identidad entera universal $(U^2 + 4D_u^2)^2 + 8U^2(U^2 - 4D_u^2) = (3U^2 - 4D_u^2)^2$, correspondiente a $q(2P_0) = -2/u$.
2. **Ubicación exacta de AB1** sobre la fibra elíptica de Weierstrass $E_{336/625} : w^2 = (t-1)(t^2 - (336/625)^2)$ en el punto independiente $Q_{\mathrm{AB1}} = (3136/625,\, 31248/3125)$, que recupera $q_0 = 7/18 \in (0,1)$ y satisface $1 - F(3/4)F(7/18) = (1271/1865)^2$.
3. **Certificación aritmética completa de AB1:** las 9 entradas son estrictamente positivas ($> 0$) y distintas por pares, $E = 425^2 = 180\,625$, $3E = 541\,875$, $\gcd(425^2, 23^2) = 1$ (primitividad global), exactamente $7/9$ cuadrados positivos en geometría $T_6$, con $600^2 < 360\,721 < 601^2$ y $471^2 < 222\,121 < 472^2$.
4. **Obstrucción de signo en $2P_0$ (Motor 3):** en la fibra $u_0 = 336/625$, la sección genérica produce $q(2P_0) = -625/168 < 0$ (fuera de $(0,1)$), en contraste con $q_{\mathrm{AB1}} = 7/18 \in (0,1)$.

### Delimitación honesta del alcance
Este teorema formaliza la estructura K3/$E_u$ positiva y certifica completamente AB1. **No** construye todavía un segundo $7/9$ estrictamente positivo distinto de AB1 ni un $8/9$ positivo, y deja abiertos el cierre global de $N_3$ y el problema general $9/9$ ($\omega(E) \ge 4$).

---

## Scientific Summary (English)

This standalone package formally certifies **Theorem `#1533`** of the MILO project in Lean `4.36.0` + Mathlib within the **strictly positive** regime ($+z^2 > 0$): (1) the universal integer identity $(U^2+4D_u^2)^2 + 8U^2(U^2-4D_u^2) = (3U^2-4D_u^2)^2$ for the generic rank-$\ge 1$ section $q(2P_0) = -2/u$ on the positive K3 surface $1 - F(p)F(q) = \square$; (2) the exact Weierstrass fiber $E_{336/625} : w^2 = (t-1)(t^2 - u_0^2)$ at $Q_{\mathrm{AB1}} = (3136/625, 31248/3125)$, recovering $q_0 = 7/18$ with $1 - F(3/4)F(7/18) = (1271/1865)^2$; and (3) complete verification of Bremner's AB1 matrix (all 9 entries strictly positive, primitive $\gcd = 1$, exact $7/9$ positive squares in $T_6$ geometry).

**Honest scope delimitation:** This theorem does not yet produce a second strictly positive $7/9$ square distinct from AB1 or an $8/9$ square, and leaves the global closure of $N_3$ and the general $9/9$ problem open.

---

## Contenido del paquete (12 archivos / 12 files)

| # | Archivo | Descripción |
|---|---|---|
| 1 | `Articulo_Cientifico_Teorema_1533.pdf` | Artículo científico compilado (A4, MiKTeX) |
| 2 | `Articulo_Cientifico_Teorema_1533.tex` | Fuente LaTeX del artículo científico |
| 3 | `Demostracion_Completa_Teorema_1533.pdf` | Demostración completa paso a paso (A4, MiKTeX) |
| 4 | `Demostracion_Completa_Teorema_1533.tex` | Fuente LaTeX de la demostración completa |
| 5 | `README.md` | Documentación científica bilingüe (ES/EN) |
| 6 | `Teorema1533FibracionK3PositivaAB1.lean` | Extracto puro del Teorema `#1533` (Lean 4.36.0) |
| 7 | `Teorema1533FibracionK3PositivaAB1Verificado.lean` | Módulo verificado con 4 motores + Teorema Maestro + `#print axioms` |
| 8 | `VERIFICACION_FINAL_LEAN.txt` | Certificado consolidado de auditoría Lean 4, SymPy y MiKTeX |
| 9 | `verificacion_lean_registro.txt` | Registro crudo de compilación serial y `#print axioms` |
| 10 | `lakefile.lean` | Configuración del paquete Lake |
| 11 | `lake-manifest.json` | Manifiesto exacto de dependencias Mathlib v4.36.0 |
| 12 | `lean-toolchain` | Versión fijada del compilador (`leanprover/lean4:v4.36.0`) |
