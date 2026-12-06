@echo off
rem Artigo 2 - Bloco 3 (32 threads): Buchstab N=1e3..1e5, Chowla bilinear N=1e3..3e4, Roda 1a volta P(7..29).
cd /d "%~dp0.."
findstr /l /c:"TODOS_PORTOES_ARTIGO2_OK" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: 022 nao terminou OK. & exit /b 11)
findstr /l /c:"S_left=+160428 S_mid=-12 S_right=+160428" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: P19 nao bateu +160428. & exit /b 12)
findstr /l /c:"rho1=0.96842 rho2=0.94060 rho2/rho1^2=1.00295" logs\022_artigo2_portoes.cmd.log >nul
if errorlevel 1 (echo PORTAO FALHOU: Buchstab N1000 nao bateu. & exit /b 13)
echo portoes ok; rodando Bloco 3 com 32 fios
cd /d artigo2_runs
echo inicio %date% %time%
.\bloco3_caixa_roda.exe run 32 saida_bloco3
echo rc=%errorlevel%
echo fim    %date% %time%
