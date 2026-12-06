@echo off
rem Artigo 2 - Bloco 2 (32 threads): Varredura continua exata [3, 1e12] (128-bit) de D_real(X) vs barreira de Holder H(X).
cd /d "%~dp0.."
findstr /l /c:"TODOS_PORTOES_ARTIGO2_OK" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: 022 nao terminou OK. & exit /b 11)
findstr /l /c:"PORTAO 1e8 (1 fio vs 32 fios): pi=5761455 pi2=440312 sum_abs=32428299372 sum_dc=102166620 -> PASSA" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: bloco2 em 1e8 nao bateu bit-a-bit. & exit /b 12)
echo portoes ok; rodando Bloco 2 ate 1e12 com 32 fios
cd /d artigo2_runs
echo inicio %date% %time%
.\bloco2_continuo_dc.exe 1e12 32 saida_bloco2_1e12
echo rc=%errorlevel%
echo fim    %date% %time%
