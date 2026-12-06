@echo off
rem Compila os 3 executaveis de artigo2_runs para a bancada (Windows 7, Dual Xeon E5-2640 v2 sem AVX2): sem /arch, CRT estatica.
call "C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" >nul
cd /d "%~dp0"
cl /nologo /O2 /openmp /EHsc /MT bloco1_altitudes.cpp /Fe:bloco1_altitudes.exe
if errorlevel 1 exit /b 1
cl /nologo /O2 /openmp /EHsc /MT bloco2_continuo_dc.cpp /Fe:bloco2_continuo_dc.exe
if errorlevel 1 exit /b 2
cl /nologo /O2 /openmp /EHsc /MT bloco3_caixa_roda.cpp /Fe:bloco3_caixa_roda.exe
if errorlevel 1 exit /b 3
echo COMPILACAO OK (3 executaveis)
